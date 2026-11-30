declare i64 @__ash_s0_integer_literal(ptr, ptr, i64, i32)
declare i64 @__ash_s0_integer_add(ptr, i64, i64)
declare i64 @__ash_s0_integer_multiply(ptr, i64, i64)
declare i32 @__ash_s0_integer_equal(ptr, i64, i64)
declare i64 @__ash_s0_integer_split256(ptr, i64)
declare i64 @__ash_s0_integer_low_byte(i64)
declare i32 @__ash_s0_integer_write(ptr, ptr, i64)
declare zeroext i1 @__ash_s0_integer_output(ptr, ptr, i64)

define hidden void @__ash_s0_integer_failure(ptr %ctx, i8 zeroext %reason) {
entry:
  %code = zext i8 %reason to i32
  call void @__ash_s0_record_integer(ptr %ctx, i32 %code)
  ret void
}

define hidden ptr @__ash_s0_integer_reserve(ptr %ctx, i64 %bytes, i64 %magnitude) {
entry:
  %room = icmp ule i64 %bytes, 18446744073709551607
  br i1 %room, label %allocate, label %failure
allocate:
  %record = call ptr @__ash_s0_reserve(ptr %ctx, i64 %bytes, i64 0, i1 false, i32 3, i64 %magnitude)
  ret ptr %record
failure:
  call void @__ash_s0_record_integer(ptr %ctx, i32 3)
  ret ptr null
}
