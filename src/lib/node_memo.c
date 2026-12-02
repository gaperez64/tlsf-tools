#include "node_memo.h"
#include "arena_budget.h"

#include <stdlib.h>

static MemoEntry *probe(MemoEntry *entries, size_t capacity, uintptr_t key) {
  uint64_t h = key;
  h ^= h >> 33;
  h *= UINT64_C(0xff51afd7ed558ccd);
  h ^= h >> 33;
  size_t i = h & (capacity - 1);
  while (entries[i].key && entries[i].key != key)
    i = (i + 1) & (capacity - 1);
  return &entries[i];
}

uintptr_t node_memo_get(const NodeMemo *m, uintptr_t key) {
  return m->capacity ? probe(m->entries, m->capacity, key)->value : 0;
}

void node_memo_put(Arena *a, NodeMemo *m, uintptr_t key, uintptr_t value) {
  if (!value || arena_failed(a) || !arena_check_budget(a, 0))
    return;
  if (m->count >= m->capacity - m->capacity / 4) {
    size_t cap = m->capacity ? 2 * m->capacity : 16;
    if (cap < m->capacity || cap > SIZE_MAX / sizeof(MemoEntry) ||
        !arena_check_budget(a, cap * sizeof(MemoEntry))) {
      arena_mark_failed(a);
      return;
    }
    MemoEntry *entries = calloc(cap, sizeof(*entries));
    if (!entries) {
      arena_mark_failed(a);
      return;
    }
    for (size_t i = 0; i < m->capacity; ++i)
      if (m->entries[i].key)
        *probe(entries, cap, m->entries[i].key) = m->entries[i];
    free(m->entries);
    m->entries = entries;
    m->capacity = cap;
  }
  MemoEntry *e = probe(m->entries, m->capacity, key);
  m->count += !e->key;
  *e = (MemoEntry){key, value};
}

void node_memo_free(NodeMemo *m) {
  free(m->entries);
  *m = (NodeMemo){0};
}
