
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
