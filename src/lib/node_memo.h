#ifndef TLSF_NODE_MEMO_H
#define TLSF_NODE_MEMO_H

#include "tlsf/ast.h"

typedef struct {
  uintptr_t key, value;
} MemoEntry;

typedef struct {
  MemoEntry *entries;
  size_t count, capacity;
} NodeMemo;

// Keys and cached values are nonzero. Insert after recursion: growth moves
// slots.
uintptr_t node_memo_get(const NodeMemo *m, uintptr_t key);
void node_memo_put(Arena *a, NodeMemo *m, uintptr_t key, uintptr_t value);
void node_memo_free(NodeMemo *m);

#endif
