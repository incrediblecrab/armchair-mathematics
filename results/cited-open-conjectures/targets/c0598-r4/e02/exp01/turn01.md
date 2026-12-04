```python
from itertools import combinations_with_replacement, product
from collections import Counter

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def has_p6(adj):
    def extend(v, available, length):
        if length == 6:
            return True
        options = adj[v] & available
        remainder = available & ~adj[v]
        return any(extend(w, remainder, length + 1) for w in bits(options))
    allv = (1 << len(adj)) - 1
    return any(extend(v, allv ^ (1 << v), 1) for v in range(len(adj)))

cycle = [(1 << ((v+1) % 6)) | (1 << ((v-1) % 6)) for v in range(6)]
def attach(adj, mask):
    v = len(adj)
    return [a | (((mask >> i) & 1) << v) for i,a in enumerate(adj)] + [mask]

masks = [m for m in range(1,64) if not has_p6(attach(cycle,m))]
pairs = {}
for a,b in combinations_with_replacement(masks,2):
    opts = tuple(e for e in (0,1)
                 if not has_p6(attach(attach(cycle,a), b | (e << 6))))
    pairs[a,b] = pairs[b,a] = opts
print("admissible masks (bit i = neighbor i):", masks)
print("mask sizes:", sorted(Counter(m.bit_count() for m in masks).items()))
print("unordered mask pairs including diagonal, by permitted edge values:",
      Counter(pairs[a,b] for a,b in combinations_with_replacement(masks,2)))

# Upper-bound experiment: keep all three cops on the cycle. Give the
# robber every individually possible mask transition, even if they
# cannot be realized simultaneously in a single graph.
n = 6 + len(masks)
R = [x | (1 << i) for i,x in enumerate(cycle)] + [0]*len(masks)
for i,m in enumerate(masks,6):
    R[i] = m | (1 << i)
    for v in bits(m):
        R[v] |= 1 << i
    for j,t in enumerate(masks,6):
        if 1 in pairs[m,t]:
            R[i] |= 1 << j
C = list(combinations_with_replacement(range(6),3))
index = {p:i for i,p in enumerate(C)}
moves = [sorted({index[tuple(sorted(d))] for d in product(
    *(bits(cycle[v] | (1 << v)) for v in p))}) for p in C]
W = [((1 << n)-1) & ~(R[a] | R[b] | R[c]) for a,b,c in C]
while True:
    print("abstract surviving (placement,robber-type) states:", sum(s.bit_count() for s in W),
          "placements with a survivor:", sum(bool(s) for s in W))
    reply = [sum(1 << r for r in range(n) if R[r] & s) for s in W]
    nextW = W.copy()
    for i,ds in enumerate(moves):
        for d in ds:
            nextW[i] &= reply[d]
    if nextW == W:
        break
    W = nextW
print("winning cycle-only starts in the overapproximation:", [p for p,s in zip(C,W) if not s])
if all(W):
    p = (0,2,4)
    print("surviving types at alternating placement:",
          [("cycle",r) if r<6 else ("mask",masks[r-6]) for r in bits(W[index[p]])])
```
