```python
import itertools, shutil, importlib.util
from collections import Counter
import networkx as nx
import numpy as np

g = nx.from_graph6_bytes(b"QhfBKWFAWD`B?bA@b?GCFK_Nw??")
ok, emb = nx.check_planarity(g)
assert ok and set(g) == set(range(18))
seen = set()
faces = [tuple(sorted(emb.traverse_face(u, v, seen)))
         for u, v in emb.edges if (u, v) not in seen]
assert len(faces) == 32 and all(len(f) == 3 for f in faces)
rim = list(emb.neighbors_cw_order(4))
rim = min(tuple(r[i:] + r[:i]) for r in (rim, rim[::-1]) for i in range(len(r)))
triples = [tuple(rim[(i+j) % len(rim)] for j in range(3)) for i in range(len(rim))]
mask = lambda s: sum(1 << v for v in s)
F = sorted(mask(f) for f in faces if 4 not in f)
full = (1 << 18) - 1
# Every union of eligible faces is a realizable touched set: protect its complement.
# Conversely the touched set of any marking is such a union.
T = {0}
for f in F:
    T.update(t | f for t in tuple(T))
# Independently enumerate every protected set (bit 4 compulsory) and close it.
inc = [sum(1 << i for i, f in enumerate(F) if f >> v & 1) for v in range(18)]
ban = [0] * (1 << 17)
for s in range(1, len(ban)):
    b = s & -s
    j = b.bit_length() - 1
    ban[s] = ban[s ^ b] | inc[j + (j >= 4)]
markings = {((1 << len(F))-1) ^ b for b in ban}
def touched(m):
    t = 0
    while m:
        b = m & -m
        t |= F[b.bit_length()-1]
        m ^= b
    return t
assert {touched(m) for m in markings} == T and len(T) == len(markings)
print("rim", rim, "eligible faces", len(F), "distinct markings per triple", len(T))
print("by actual untouched size", sorted(Counter(18-t.bit_count() for t in T).items()))
print("compilers", [(s,shutil.which(s)) for s in ("c++","g++","clang++")],
      "numba", bool(importlib.util.find_spec("numba")))
N = 1 << 17
x = np.arange(N, dtype=np.int32)
def count(constraints):
    a = np.ones(N, dtype=np.int32)
    for h in sorted(set(constraints), key=int.bit_count):
        y = x & h  # bit 17 pinned to zero, including when h contains 17
        a &= (y != 0) & (y != h)
    B = int(a.sum())
    for k in range(17):
        z = a.reshape(-1, 2, 1 << k)
        p = z[:, 0].copy()
        z[:, 0] += z[:, 1]
        z[:, 1] = p - z[:, 1]
    num = int((a.astype(np.int64)**3).sum())
    assert num % N == 0
    return num // N, B
for q in triples:
    h = g.copy()
    h.remove_edges_from((4,v) for v in rim if v not in q)
    assert min(dict(h.degree()).values()) >= 3
    nb = [mask(h[v]) for v in range(18)]
    samples = [(t, count([f for f in F if f & t == f] +
                         [nb[v] for v in range(18) if not (t >> v & 1)]))
               for t in T if t == 0 or t.bit_count() >= 16]
    best = min((c,B,full^t) for t,(c,B) in samples)
    print("triple", q, "unmarked", dict(samples)[0], "all eligible", dict(samples)[full ^ 16],
          "best(sample): count,|B|,untouched-mask", best, flush=True)
```
