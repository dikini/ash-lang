target triple = "x86_64-pc-linux-gnu"

%Cons = type { i8, ptr }

define i1 @fold(i1 %total, ptr %xs) {
entry:
  br label %loop
loop:
  %acc = phi i1 [ %total, %entry ], [ %next, %step ]
  %cursor = phi ptr [ %xs, %entry ], [ %rest, %step ]
  %empty = icmp eq ptr %cursor, null
  br i1 %empty, label %done, label %step
step:
  %bit_addr = getelementptr %Cons, ptr %cursor, i32 0, i32 0
  %rest_addr = getelementptr %Cons, ptr %cursor, i32 0, i32 1
  %byte = load i8, ptr %bit_addr
  %bit = trunc i8 %byte to i1
  %rest = load ptr, ptr %rest_addr
  %next = xor i1 %acc, %bit
  br label %loop
done:
  ret i1 %acc
}

declare { i32, i1 } @llvm.sadd.with.overflow.i32(i32, i32)
declare { i32, i1 } @llvm.smul.with.overflow.i32(i32, i32)

define { i1, i32 } @chain(i32 %a, i32 %b, i32 %c) {
entry:
  %added = call { i32, i1 } @llvm.sadd.with.overflow.i32(i32 %a, i32 %b)
  %sum = extractvalue { i32, i1 } %added, 0
  %add_failed = extractvalue { i32, i1 } %added, 1
  br i1 %add_failed, label %overflow, label %multiply
multiply:
  %multiplied = call { i32, i1 } @llvm.smul.with.overflow.i32(i32 %sum, i32 %c)
  %product = extractvalue { i32, i1 } %multiplied, 0
  %mul_failed = extractvalue { i32, i1 } %multiplied, 1
  br i1 %mul_failed, label %overflow, label %done
done:
  %result = insertvalue { i1, i32 } { i1 true, i32 0 }, i32 %product, 1
  ret { i1, i32 } %result
overflow:
  ret { i1, i32 } { i1 false, i32 0 }
}

define internal i1 @after_ask(ptr %env, i1 %reply) {
  %mask = load i1, ptr %env
  %answer = xor i1 %reply, %mask
  ret i1 %answer
}

define internal i1 @ask(i1 %accept, i1 %payload, ptr %code, ptr %env) {
entry:
  br i1 %accept, label %resume, label %decline
resume:
  %answer = call i1 %code(ptr %env, i1 %payload)
  ret i1 %answer
decline:
  ret i1 false
}

define i1 @dispatch_calls(i1 %accept, i1 %payload, i1 %mask) {
  %env = alloca i1
  store i1 %mask, ptr %env
  %answer = call i1 @ask(i1 %accept, i1 %payload, ptr @after_ask, ptr %env)
  ret i1 %answer
}

define i1 @dispatch(i1 %accept, i1 %payload, i1 %mask) {
entry:
  br i1 %accept, label %after_ask, label %decline
after_ask:
  %answer = xor i1 %payload, %mask
  ret i1 %answer
decline:
  ret i1 false
}
