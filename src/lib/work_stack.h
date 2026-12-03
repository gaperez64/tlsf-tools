#ifndef TLSF_WORK_STACK_H
#define TLSF_WORK_STACK_H

#include "tlsf/arena.h"
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

// The first few frames stay local. Arena-backed walks can return from any
// state. Standalone walks release their spill buffer with WORK_FREE.
typedef struct {
  void *items;
  size_t count, capacity;
} WorkStack;

#define WORK_STACK_N(T, s, n)                                                  \
  T s##_local[(n)];                                                            \
  WorkStack s = {s##_local, 0, (n)}
#define WORK_STACK(T, s) WORK_STACK_N(T, s, 16)

static inline bool work_push(WorkStack *s, Arena *arena, const void *local,
                             size_t width, size_t align, const void *value) {
  if (s->count == s->capacity) {
    void *next = nullptr;
    if (s->capacity <= SIZE_MAX / width / 2) {
      size_t bytes = 2 * s->capacity * width;
      next = arena ? arena_alloc_aligned(arena, bytes, align) : malloc(bytes);
    }
    if (!next) {
      if (arena)
        arena_mark_failed(arena);
      return false;
    }
    memcpy(next, s->items, s->count * width);
    if (!arena && s->items != local)
      free(s->items);
    s->items = next;
    s->capacity *= 2;
  }
  size_t offset = s->count * width;
  memcpy((char *)s->items + offset, value, width);
  ++s->count;
  return true;
}

#define WORK_PUSH(s, arena, ...)                                               \
  work_push(&(s), (arena), s##_local, sizeof(s##_local[0]),                    \
            _Alignof(typeof(s##_local[0])),                                    \
            (typeof(s##_local[0])[]){__VA_ARGS__})
#define WORK_ITEMS(s) ((typeof(s##_local[0]) *)(s).items)
#define WORK_TOP(s) (WORK_ITEMS(s)[(s).count - 1])
#define WORK_POP(s) (WORK_ITEMS(s)[--(s).count])
#define WORK_FREE(s)                                                           \
  do {                                                                         \
    if ((s).items != s##_local)                                                \
      free((s).items);                                                         \
  } while (0)

#endif
