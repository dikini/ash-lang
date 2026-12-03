; Prefix of the invocation owned by runtime.c.
; Allocation list head, work remaining, successful reservations, primary failure reason.
%invocation = type { ptr, i64, i64, i32 }

declare hidden i32 @__ash_s0_start(i32, ptr, ptr, ptr, i64, i32)
declare hidden void @__ash_s0_scalar_output(ptr, ptr)
declare hidden zeroext i1 @__ash_s0_capture_output(ptr, ptr, i64, ptr, ptr)
declare hidden void @__ash_s0_record_failure(ptr, i32)
declare hidden void @__ash_s0_record_work(ptr, i64, i64, i32)
declare hidden void @__ash_s0_record_reservation(ptr, i32, i64, i32)
declare hidden void @__ash_s0_record_control(ptr, i32)
declare hidden void @__ash_s0_record_integer(ptr, i32)
declare hidden void @__ash_s0_record_observation(ptr, i32)

define internal zeroext i1 @__ash_s0_charge(ptr %ctx, i64 %work) {
entry:
  %paid = call i1 @__ash_s0_charge_at(ptr %ctx, i64 %work, i32 0)
  ret i1 %paid
}

define internal i1 @__ash_s0_charge_at(ptr %ctx, i64 %work, i32 %phase) {
entry:
  %slot = getelementptr %invocation, ptr %ctx, i32 0, i32 1
  %available = load i64, ptr %slot
  %enough = icmp uge i64 %available, %work
  br i1 %enough, label %pay, label %failure
pay:
  %left = sub i64 %available, %work
  store i64 %left, ptr %slot
  ret i1 true
failure:
  call void @__ash_s0_record_work(ptr %ctx, i64 %work, i64 %available, i32 %phase)
  ret i1 false
}

define internal ptr @__ash_s0_reserve(ptr %ctx, i64 %bytes, i64 %work, i1 %forced, i32 %site, i64 %requested) {
entry:
  ; Native pair replies charge in access and callable records charge in capture.
  %native = icmp eq i32 %site, 2
  %capture = icmp eq i32 %site, 4
  %other = select i1 %capture, i32 2, i32 0
  %phase = select i1 %native, i32 1, i32 %other
  %paid = call i1 @__ash_s0_charge_at(ptr %ctx, i64 %work, i32 %phase)
  br i1 %paid, label %check, label %work_failure
check:
  br i1 %forced, label %storage_failure, label %allocate
allocate:
  ; Every admitted record aligns to at most a pointer on x86-64 GNU.
  ; The caller checks variable sizes before entry.
  %size = add i64 %bytes, 8
  %node = call ptr @malloc(i64 %size)
  %ok = icmp ne ptr %node, null
  br i1 %ok, label %own, label %storage_failure
own:
  %previous_head = load ptr, ptr %ctx
  store ptr %previous_head, ptr %node
  store ptr %node, ptr %ctx
  %count = getelementptr %invocation, ptr %ctx, i32 0, i32 2
  %previous_count = load i64, ptr %count
  %next_count = add i64 %previous_count, 1
  store i64 %next_count, ptr %count
  %record = getelementptr i8, ptr %node, i64 8
  ret ptr %record
storage_failure:
  %injected = zext i1 %forced to i32
  call void @__ash_s0_record_reservation(ptr %ctx, i32 %site, i64 %requested, i32 %injected)
  ret ptr null
work_failure:
  ret ptr null
}
