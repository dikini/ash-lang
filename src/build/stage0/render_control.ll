; Explicit renderer frames retain the value, closure arguments, and child position.
%s0_render = type { ptr, i64, ptr, ptr, i64, i1, ptr }
%s0_observer = type { ptr, ptr, ptr }

define internal ptr @__ash_s0_render_push(ptr %ctx, ptr %parent, ptr %runner, ptr %stream, i64 %word, ptr %path, ptr %arguments, ptr %incoming, i1 %flat, i64 %scratch) {
entry:
  %bytes = add i64 ptrtoint (ptr getelementptr (%s0_render, ptr null, i64 1) to i64), %scratch
  %frame = call ptr @__ash_s0_push_control(ptr %ctx, ptr %parent, ptr %runner, i64 %bytes, ptr null)
  %allocated = icmp ne ptr %frame, null
  br i1 %allocated, label %initialize, label %return
initialize:
  %data = getelementptr %s0_control, ptr %frame, i64 1
  store ptr %stream, ptr %data
  %word_slot = getelementptr %s0_render, ptr %data, i32 0, i32 1
  store i64 %word, ptr %word_slot
  %path_slot = getelementptr %s0_render, ptr %data, i32 0, i32 2
  store ptr %path, ptr %path_slot
  %arguments_slot = getelementptr %s0_render, ptr %data, i32 0, i32 3
  store ptr %arguments, ptr %arguments_slot
  %phase = getelementptr %s0_render, ptr %data, i32 0, i32 4
  store i64 0, ptr %phase
  %flat_slot = getelementptr %s0_render, ptr %data, i32 0, i32 5
  store i1 %flat, ptr %flat_slot
  %incoming_slot = getelementptr %s0_render, ptr %data, i32 0, i32 6
  store ptr %incoming, ptr %incoming_slot
  br label %return
return:
  ret ptr %frame
}
