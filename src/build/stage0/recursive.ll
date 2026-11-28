
; A marked word points to the slot of a guarded recursive data member.
; Its initializer publishes a constructor. Only fields can link back.
define internal ptr @__ash_s0_resolve_record(ptr %value) {
entry:
  %word = ptrtoint ptr %value to i64
  %tag = and i64 %word, 1
  %marked = icmp ne i64 %tag, 0
  br i1 %marked, label %resolve, label %direct
resolve:
  %address = and i64 %word, -2
  %slot = inttoptr i64 %address to ptr
  %record = load ptr, ptr %slot
  ret ptr %record
direct:
  ret ptr %value
}

%render_path = type { ptr, ptr }

define internal i1 @__ash_s0_on_path(ptr %value, ptr %path) {
entry:
  br label %walk
walk:
  %node = phi ptr [ %path, %entry ], [ %parent, %next ]
  %end = icmp eq ptr %node, null
  br i1 %end, label %absent, label %check
check:
  %seen = load ptr, ptr %node
  %same = icmp eq ptr %seen, %value
  br i1 %same, label %present, label %next
next:
  %link = getelementptr %render_path, ptr %node, i32 0, i32 1
  %parent = load ptr, ptr %link
  br label %walk
present:
  ret i1 true
absent:
  ret i1 false
}
