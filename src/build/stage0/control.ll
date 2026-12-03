; Active explicit control is separate from invocation-owned Ash backing.
; The remaining addressable bytes descend with each live frame.
; Tests may inject a smaller capacity at the same reservation boundary.
; Header fields are parent, step, remaining bytes, reply address, and child reply.
target triple = "x86_64-unknown-linux-gnu"

%s0_control = type { ptr, ptr, i64, ptr, { i1, i64 } }

@__ash_s0_control_limit_value = external hidden constant i64
declare hidden void @__ash_s0_record_control(ptr, i32)
declare ptr @malloc(i64)
declare void @free(ptr)

define hidden ptr @__ash_s0_push_control(ptr %ctx, ptr %parent, ptr %step, i64 %slots, ptr %reply) {
entry:
  %limit = load i64, ptr @__ash_s0_control_limit_value
  %root = icmp eq ptr %parent, null
  br i1 %root, label %check, label %nested
nested:
  %parent_left = getelementptr %s0_control, ptr %parent, i32 0, i32 2
  %parent_bytes = load i64, ptr %parent_left
  br label %check
check:
  %available = phi i64 [ %limit, %entry ], [ %parent_bytes, %nested ]
  %header = icmp uge i64 %available, ptrtoint (ptr getelementptr (%s0_control, ptr null, i64 1) to i64)
  %payload = sub i64 %available, ptrtoint (ptr getelementptr (%s0_control, ptr null, i64 1) to i64)
  %fits = icmp ule i64 %slots, %payload
  %room = and i1 %header, %fits
  br i1 %room, label %allocate, label %capacity
capacity:
  call void @__ash_s0_record_control(ptr %ctx, i32 1)
  ret ptr null
allocate:
  %size = add i64 %slots, ptrtoint (ptr getelementptr (%s0_control, ptr null, i64 1) to i64)
  %frame = call ptr @malloc(i64 %size)
  %denied = icmp eq ptr %frame, null
  br i1 %denied, label %storage, label %publish
storage:
  call void @__ash_s0_record_control(ptr %ctx, i32 0)
  ret ptr null
publish:
  store ptr %parent, ptr %frame
  %step_slot = getelementptr %s0_control, ptr %frame, i32 0, i32 1
  store ptr %step, ptr %step_slot
  %remaining = sub i64 %available, %size
  %left = getelementptr %s0_control, ptr %frame, i32 0, i32 2
  store i64 %remaining, ptr %left
  %destination = getelementptr %s0_control, ptr %frame, i32 0, i32 3
  store ptr %reply, ptr %destination
  ret ptr %frame
}

define hidden ptr @__ash_s0_pop_control(ptr %frame) {
entry:
  %parent = load ptr, ptr %frame
  call void @free(ptr %frame)
  ret ptr %parent
}

; A tail transfer keeps the original parent and result destination. Replacing
; a frame releases its capacity before reserving a larger one.
define hidden ptr @__ash_s0_enter_control(ptr %ctx, ptr %parent, ptr %step, i64 %slots, ptr %reply, ptr %reused) {
entry:
  %fresh = icmp eq ptr %reused, null
  br i1 %fresh, label %push, label %inspect
inspect:
  %limit = load i64, ptr @__ash_s0_control_limit_value
  %root = icmp eq ptr %parent, null
  br i1 %root, label %compare, label %nested
nested:
  %parent_left = getelementptr %s0_control, ptr %parent, i32 0, i32 2
  %parent_bytes = load i64, ptr %parent_left
  br label %compare
compare:
  %available = phi i64 [ %limit, %inspect ], [ %parent_bytes, %nested ]
  %old_left_slot = getelementptr %s0_control, ptr %reused, i32 0, i32 2
  %old_left = load i64, ptr %old_left_slot
  %capacity = sub i64 %available, %old_left
  %payload = sub i64 %capacity, ptrtoint (ptr getelementptr (%s0_control, ptr null, i64 1) to i64)
  %fits = icmp ule i64 %slots, %payload
  br i1 %fits, label %reuse, label %replace
reuse:
  %step_slot = getelementptr %s0_control, ptr %reused, i32 0, i32 1
  store ptr %step, ptr %step_slot
  ret ptr %reused
replace:
  call void @free(ptr %reused)
  br label %push
push:
  %frame = call ptr @__ash_s0_push_control(ptr %ctx, ptr %parent, ptr %step, i64 %slots, ptr %reply)
  ret ptr %frame
}

define hidden ptr @__ash_s0_return_control(ptr %frame, { i1, i64 } %value) {
entry:
  %destination = getelementptr %s0_control, ptr %frame, i32 0, i32 3
  %reply = load ptr, ptr %destination
  store { i1, i64 } %value, ptr %reply
  %parent = call ptr @__ash_s0_pop_control(ptr %frame)
  ret ptr %parent
}

define hidden void @__ash_s0_run_control(ptr %ctx, ptr %first) {
entry:
  br label %loop
loop:
  %frame = phi ptr [ %first, %entry ], [ %next, %step ]
  %done = icmp eq ptr %frame, null
  br i1 %done, label %return, label %step
step:
  %address = getelementptr %s0_control, ptr %frame, i32 0, i32 1
  %runner = load ptr, ptr %address
  %next = call ptr %runner(ptr %ctx, ptr %frame)
  br label %loop
return:
  ret void
}
