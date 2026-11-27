define i32 @test_fold(i32 %seed, ptr %xs) {
  %bit = trunc i32 %seed to i1
  %res = call i1 @fold(i1 %bit, ptr %xs)
  %result = zext i1 %res to i32
  ret i32 %result
}
