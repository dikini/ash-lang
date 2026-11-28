; Keep the view, current child, and active-path link in the explicit frame.
%s0_render = type { ptr, i64, ptr, i64, { ptr, ptr } }

define internal ptr @__ash_s0_render_push(ptr %ctx, ptr %parent, ptr %runner, ptr %stream, i64 %word, ptr %path) {
entry:
  %frame = call ptr @__ash_s0_push_control(ptr %ctx, ptr %parent, ptr %runner, i64 ptrtoint (ptr getelementptr (%s0_render, ptr null, i64 1) to i64), ptr null)
  %allocated = icmp ne ptr %frame, null
  br i1 %allocated, label %initialize, label %return
initialize:
  %data = getelementptr %s0_control, ptr %frame, i64 1
  store ptr %stream, ptr %data
  %word_slot = getelementptr %s0_render, ptr %data, i32 0, i32 1
  store i64 %word, ptr %word_slot
  %path_slot = getelementptr %s0_render, ptr %data, i32 0, i32 2
  store ptr %path, ptr %path_slot
  %phase = getelementptr %s0_render, ptr %data, i32 0, i32 3
  store i64 0, ptr %phase
  br label %return
return:
  ret ptr %frame
}
