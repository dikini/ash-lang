define i32 @test_chain(i32 %a, i32 %b, i32 %c, ptr %out) {
  %a8 = trunc i32 %a to i8
  %b8 = trunc i32 %b to i8
  %c8 = trunc i32 %c to i8
  %res = call { i1, i32 } @chain_bytes(i8 %a8, i8 %b8, i8 %c8)
  %ok = extractvalue { i1, i32 } %res, 0
  %value = extractvalue { i1, i32 } %res, 1
  store i32 %value, ptr %out
  %result = zext i1 %ok to i32
  ret i32 %result
}
