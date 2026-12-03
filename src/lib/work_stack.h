#ifndef TLSF_WORK_STACK_H
#define TLSF_WORK_STACK_H

#include "tlsf/arena.h"
#include <string.h>

// Spill buffers belong to the active walk until it leaves scope, including on
// early return. The arena keeps idle buffers for later walks.
typedef struct {
  void *items;
  size_t count, capacity;
  struct WorkBuffer *spill;
} WorkStack;

bool work_grow(WorkStack *s, Arena *arena, size_t width);
void work_release(struct WorkBuffer *spill);

static inline void work_cleanup(WorkStack *s) {
  if (s->spill)
    work_release(s->spill);
}

#define WORK_STACK_N(T, s, n)                                                  \
  T s##_local[(n)];                                                            \
  [[gnu::cleanup(work_cleanup)]] WorkStack s = {s##_local, 0, (n), nullptr}
#define WORK_STACK(T, s) WORK_STACK_N(T, s, 16)

static inline bool work_push(WorkStack *s, Arena *arena, size_t width,
                             const void *value) {
  if (s->count == s->capacity && !work_grow(s, arena, width))
    return false;
  size_t offset = s->count * width;
  memcpy((char *)s->items + offset, value, width);
  ++s->count;
  return true;
}

#define WORK_PUSH(s, arena, ...)                                               \
  work_push(&(s), (arena), sizeof(s##_local[0]),                               \
            (typeof(s##_local[0])[]){__VA_ARGS__})
#define WORK_ITEMS(s) ((typeof(s##_local[0]) *)(s).items)
#define WORK_TOP(s) (WORK_ITEMS(s)[(s).count - 1])
#define WORK_POP(s) (WORK_ITEMS(s)[--(s).count])

#endif
