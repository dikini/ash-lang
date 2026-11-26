define i32 @test_chain(i32 %a, i32 %b, i32 %c, ptr %out, ptr %entered) {
  %res = call { i1, i32 } @chain(i32 %a, i32 %b, i32 %c, ptr %entered)
  %ok = extractvalue { i1, i32 } %res, 0
  %value = extractvalue { i1, i32 } %res, 1
  store i32 %value, ptr %out
  %result = zext i1 %ok to i32
  ret i32 %result
}
