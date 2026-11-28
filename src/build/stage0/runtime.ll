; Invocation state is private to one run. The program passes it explicitly.
; Head of the owned allocations, work remaining, failure reason, and number of successful backing reservations.
%invocation = type { ptr, i64, i8, i64 }

declare ptr @malloc(i64)
declare void @free(ptr)
declare i32 @puts(ptr)
declare i32 @fputs(ptr, ptr)
declare i32 @fflush(ptr)
declare i32 @printf(ptr, ...)
@stderr = external global ptr
@stdout = external global ptr

define hidden zeroext i1 @__ash_s0_charge(ptr %ctx, i64 %work) {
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
  call void @__ash_s0_record_failure(ptr %ctx, i8 1)
  ret i1 false
}

define internal ptr @__ash_s0_reserve(ptr %ctx, i64 %bytes, i64 %work, i1 %forced) {
entry:
  %remaining = getelementptr %invocation, ptr %ctx, i32 0, i32 1
  %available = load i64, ptr %remaining
  %can_pay = icmp uge i64 %available, %work
  br i1 %can_pay, label %paid, label %work_failure
paid:
  %left = sub i64 %available, %work
  store i64 %left, ptr %remaining
  br i1 %forced, label %storage_failure, label %allocate
allocate:
  ; Every admitted record aligns to at most a pointer on x86-64 GNU.
  ; Record sizes are constants from bounded declarations.
  %size = add i64 %bytes, 8
  %node = call ptr @malloc(i64 %size)
  %ok = icmp ne ptr %node, null
  br i1 %ok, label %own, label %storage_failure
own:
  %previous_head = load ptr, ptr %ctx
  store ptr %previous_head, ptr %node
  store ptr %node, ptr %ctx
  %count = getelementptr %invocation, ptr %ctx, i32 0, i32 3
  %previous_count = load i64, ptr %count
  %next_count = add i64 %previous_count, 1
  store i64 %next_count, ptr %count
  %record = getelementptr i8, ptr %node, i64 8
  ret ptr %record
work_failure:
  br label %failure
storage_failure:
  br label %failure
failure:
  %reason = phi i8 [ 1, %work_failure ], [ 2, %storage_failure ]
  call void @__ash_s0_record_failure(ptr %ctx, i8 %reason)
  ret ptr null
}

define internal void @__ash_s0_record_failure(ptr %ctx, i8 %reason) {
entry:
  %reason_slot = getelementptr %invocation, ptr %ctx, i32 0, i32 2
  store i8 %reason, ptr %reason_slot
  ret void
}

define internal void @__ash_s0_release(ptr %ctx) {
entry:
  %head = load ptr, ptr %ctx
  br label %loop
loop:
  %node = phi ptr [ %head, %entry ], [ %next, %free_node ]
  %done = icmp eq ptr %node, null
  br i1 %done, label %return, label %free_node
free_node:
  %next = load ptr, ptr %node
  call void @free(ptr %node)
  br label %loop
return:
  ret void
}
