/* Captured compound-result observation hook, linked only when display is needed. */

bool __ash_s0_capture_output(struct AshInvocation *ctx, struct AshOutput *output,
                             uint64_t value, AshRender render, const char *suffix) {
    FILE *stream = open_memstream(&output->owned, &output->length);
    if (!stream) {
        __ash_s0_failure(ctx, ASH_HEAP, (struct AshResourceFailure){
            ASH_ALLOCATOR,
            ASH_EVALUATION, ASH_RESULT_CELLS, true, false, 1, 0
        });
        return false;
    }
    int32_t shown = render(ctx, stream, value);
    if (shown != 1 && !ctx->reason)
        __ash_s0_record_observation(ctx, ASH_STORAGE);
    if (fclose(stream) != 0) {
        __ash_s0_failure(ctx, ASH_STORAGE, (struct AshResourceFailure){
            ASH_STORAGE, ASH_TEARDOWN, ASH_RESULT_CELLS, false, false, 0, 0
        });
    } else if (!output->owned && !ctx->reason) {
        __ash_s0_record_observation(ctx, ASH_STORAGE);
    }
    output->text = output->owned;
    output->suffix = suffix;
    return !ctx->reason;
}
