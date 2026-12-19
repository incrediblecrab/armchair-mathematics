```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
import numpy as np

# Bit t of a table represents the 4-by-4 cross-edge mask t, row-major.
# The four unmarked vertices on each side are indexed in increasing order.
M = 1 << 16
x = np.arange(M, dtype=np.uint32)
def bits(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")
universe = (1 << M) - 1
has = [bits((x >> j) & 1) for j in range(16)]
weight = [bits(np.array([i.bit_count() == w for i in range(M)])) for w in range(17)]

@lru_cache(None)
def supersets(m):
    if not m:
        return universe
    b = m & -m
    return has[b.bit_length()-1] & supersets(m ^ b)

six = list(combinations(range(10), 6))
aps = [[(a,f),(b,f),(b,e),(c,e),(c,d)] for a,b,c,d,e,f in six]
marked = []
for ar in range(5):
    for br in range(5):
        remap = {}
        for i in range(5):
            for j in range(5):
                if i != ar and j != br:
                    remap[5*i+j] = 4*(i-(i>ar)) + j-(j>br)
        live = sum(1 << k for k in remap)
        marked.append((live, remap))

table_sizes = Counter()
clause_sizes = Counter()
by_weight = [0]*17
any_order = 0
n_tables = 0
for apos in combinations(range(10), 5):
    A = set(apos)
    B = sorted(set(range(10)) - A)
    index = {v:i for i,v in enumerate(apos)} | {v:i for i,v in enumerate(B)}
    raw = set()
    for path in aps:
        need = 0
        for u,v in path:
            if (u in A) != (v in A):
                i,j = (u,v) if u in A else (v,u)
                need |= 1 << (5*index[i] + index[j])
        assert need
        raw.add(need)
    minimal = []
    for m in sorted(raw, key=int.bit_count):
        if not any((p & m) == p for p in minimal):
            minimal.append(m)
    for live, remap in marked:
        excluded = 0
        k = 0
        for m in minimal:
            if m & ~live:
                continue
            z, q = m, 0
            while z:
                b = z & -z
                q |= 1 << remap[b.bit_length()-1]
                z ^= b
            excluded |= supersets(q)
            k += 1
        good = universe ^ excluded
        assert good & 1
        any_order |= good
        clause_sizes[k] += 1
        table_sizes[good.bit_count()] += 1
        for w in range(17):
            by_weight[w] += (good & weight[w]).bit_count()
        n_tables += 1

assert n_tables == 252*25 and sum(by_weight) == sum(i*c for i,c in table_sizes.items())
print("marked tables, assignments tested, order/mask survivors:",
      n_tables, n_tables*M, sum(by_weight))
print("survivors by #blue free edges, weights 0..16:", by_weight)
print("distinct table sizes, min, max:", len(table_sizes), min(table_sizes), max(table_sizes))
print("minimal forbidden conjunction counts (count:number of tables):", sorted(clause_sizes.items()))
print("masks admitting an order with fixed nonanchor orders:", any_order.bit_count())

# Forget both nonanchor orders exactly; compare this pruning to blue-K6 avoidance.
ordered_ok = any_order.to_bytes(M//8, "little")
P = list(permutations(range(4)))
col = [[sum(((r >> p[j]) & 1) << j for j in range(4)) for r in range(16)] for p in P]
def orbit(m):
    rows = [(m >> (4*i)) & 15 for i in range(4)]
    out = set()
    for c in col:
        r = [c[i] for i in rows]
        for a,b,d,e in P:
            out.add(r[a] | (r[b]<<4) | (r[d]<<8) | (r[e]<<12))
    return out

def blue_k6(m):
    rows = [(m >> (4*i)) & 15 for i in range(4)]
    for k in (2,3,4):
        for rr in combinations(rows,k):
            common = 15
            for r in rr:
                common &= r
            if common.bit_count()+k >= 6:
                return True
    return False

seen = bytearray(M)
possible = bytearray(M)
reps = []
summary = Counter()
for m in range(M):
    if seen[m]:
        continue
    o = orbit(m)
    ok = any(ordered_ok[t//8] & (1 << (t%8)) for t in o)
    k6 = blue_k6(m)
    assert not (ok and k6)
    for t in o:
        seen[t] = 1
        possible[t] = int(ok)
    reps.append(m)
    summary[m.bit_count(), "orderable" if ok else "K6" if k6 else "order-only exclusion"] += 1
print("unlabelled pair types (sides distinguished):", len(reps))
print("weight : orderable, order-only exclusion, contains K6")
for w in range(17):
    print(w, *(summary[w,s] for s in ("orderable","order-only exclusion","K6")))
obstructions = [
    m for m in reps if not possible[m] and
    all(possible[m ^ (1<<j)] for j in range(16) if m & (1<<j))
]
print("minimal unordered forbidden cross masks; (hex, contains K6):",
      [(f"{m:04x}",blue_k6(m)) for m in obstructions])
```
