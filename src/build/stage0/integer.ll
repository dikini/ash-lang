declare i64 @__ash_s0_integer_literal(ptr, ptr, i64, i32)
declare i64 @__ash_s0_integer_add(ptr, i64, i64)
declare i64 @__ash_s0_integer_multiply(ptr, i64, i64)
declare i32 @__ash_s0_integer_equal(ptr, i64, i64)
declare i32 @__ash_s0_integer_print(ptr, i64)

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

define hidden void @__ash_s0_integer_failure(ptr %ctx, i8 zeroext %reason) {
entry:
  call void @__ash_s0_record_failure(ptr %ctx, i8 %reason)
  ret void
}

define hidden ptr @__ash_s0_integer_reserve(ptr %ctx, i64 %bytes) {
entry:
  %room = icmp ule i64 %bytes, 18446744073709551607
  br i1 %room, label %allocate, label %failure
allocate:
  %record = call ptr @__ash_s0_reserve(ptr %ctx, i64 %bytes, i64 0, i1 false)
  ret ptr %record
failure:
  call void @__ash_s0_record_failure(ptr %ctx, i8 3)
  ret ptr null
}
