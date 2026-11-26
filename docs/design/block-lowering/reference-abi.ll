define i32 @test_chain(i32 %a, i32 %b, i32 %c, ptr %out) {
  %res = call { i1, i32 } @chain(i32 %a, i32 %b, i32 %c)
  %ok = extractvalue { i1, i32 } %res, 0
  %value = extractvalue { i1, i32 } %res, 1
  store i32 %value, ptr %out
  %result = zext i1 %ok to i32
  ret i32 %result
}
define i32 @test_dispatch(i32 %accept, i32 %payload, i32 %mask) {
  %accept_bit = trunc i32 %accept to i1
  %payload_bit = trunc i32 %payload to i1
  %mask_bit = trunc i32 %mask to i1
  %res = call i1 @dispatch(i1 %accept_bit, i1 %payload_bit, i1 %mask_bit)
  %result = zext i1 %res to i32
  ret i32 %result
}

define i32 @test_dispatch_calls(i32 %accept, i32 %payload, i32 %mask) {
  %accept_bit = trunc i32 %accept to i1
  %payload_bit = trunc i32 %payload to i1
  %mask_bit = trunc i32 %mask to i1
  %res = call i1 @dispatch_calls(i1 %accept_bit, i1 %payload_bit, i1 %mask_bit)
  %result = zext i1 %res to i32
  ret i32 %result
}
