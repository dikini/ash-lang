
declare ptr @__ash_s0_packed_copy(ptr, ptr, i64, i32)
declare zeroext i8 @__ash_s0_packed_utf8(ptr, ptr)
declare zeroext i8 @__ash_s0_packed_equal(ptr, ptr, ptr)
declare zeroext i8 @__ash_s0_packed_appendable(ptr, i64)
declare zeroext i8 @__ash_s0_packed_contains(ptr, ptr, i64)
declare i64 @__ash_s0_packed_byte(ptr, i64)
declare i32 @__ash_s0_packed_write(ptr, ptr, ptr, i32)

define hidden ptr @__ash_s0_packed_reserve(ptr %ctx, i64 %size, i64 %work, i32 %forced) {
entry:
  %refuse = icmp ne i32 %forced, 0
  %requested = sub i64 %size, 8
  %record = call ptr @__ash_s0_reserve(ptr %ctx, i64 %size, i64 %work, i1 %refuse, i32 3, i64 %requested)
  ret ptr %record
}
