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
