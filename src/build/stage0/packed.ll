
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
  %record = call ptr @__ash_s0_reserve(ptr %ctx, i64 %size, i64 %work, i1 %refuse)
  %missing = icmp eq ptr %record, null
  br i1 %missing, label %failure, label %done
failure:
  %slot = getelementptr %invocation, ptr %ctx, i32 0, i32 2
  %reason = load i8, ptr %slot
  %storage = icmp eq i8 %reason, 2
  %packed_reason = select i1 %storage, i8 4, i8 %reason
  store i8 %packed_reason, ptr %slot
  br label %done
done:
  ret ptr %record
}
