```python
from itertools import combinations, product
from collections import Counter
from math import gcd, comb
import numpy as np

def moduli(q):
    return sorted(set(range(1, 3**q + 1)) |
                  ({11*t for t in range(1, 3**(q-1) + 1)} if q else set()))

def planes(q):
    # For 0 < a_1/Q < ... < a_q/Q < 1, record every possible
    # equality of two triple sums from {0,a_1,...,a_q} modulo Q.
    out = []
    for w in product(range(-3, 4), repeat=q):
        if next((v for v in w if v), 0) <= 0:
            continue
        if sum(max(0, v) for v in w) > 3 or sum(max(0, -v) for v in w) > 3:
            continue
        vertices = [sum(w[i:]) for i in range(q+1)]
        for c in range(min(vertices)+1, max(vertices)):
            if gcd(*w, c) == 1:
                out.append((w, c))
    return out

def quotient_cover(q):
    pp = planes(q)
    W = np.array([w for w, c in pp], dtype=np.int16).reshape(len(pp), q)
    C = np.array([c for w, c in pp], dtype=np.int16)
    first, buckets = {}, {}
    for Q in moduli(q):
        if Q <= q:
            buckets[Q] = Counter()
            continue
        A = np.array(list(combinations(range(1, Q), q)), dtype=np.int16)
        counts = Counter()
        for start in range(0, len(A), 8192):
            a = A[start:start+8192]
            hits = np.packbits(a @ W.T == Q*C, axis=1, bitorder="little")
            rows, indices, nums = np.unique(hits, axis=0, return_index=True,
                                            return_counts=True)
            for row, idx, num in zip(rows, indices, nums):
                sig = int.from_bytes(row.tobytes(), "little")
                counts[sig] += int(num)
                first.setdefault(sig, (Q, *map(int, a[idx])))
        assert sum(counts.values()) == comb(Q-1, q)
        buckets[Q] = counts

    # A target is allowed to introduce extra triple-sum equalities.
    # Requiring the SAME integer carry c retains the vertical coordinate
    # without any coprimality assumption on m and Q.
    ordered = sorted(first, key=lambda s: first[s])
    target = {s: next(first[t] for t in ordered if s & t == s) for s in first}
    reps = set(target.values())
    for s, (P, *b) in target.items():
        assert 0 < b[0] and b[-1] < P and len(set(b)) == q
        assert all(sum(x*y for x,y in zip(w,b)) == c*P
                   for j,(w,c) in enumerate(pp) if s >> j & 1)
    print("q =", q, "carry planes =", len(pp), "source signatures =", len(first),
          "target supports by Q =", sorted(Counter(p[0] for p in reps).items()))
    print("source Q : (ordered-increasing supports, distinct selected targets)")
    print({Q: (sum(h.values()), len({target[s] for s in h})) for Q,h in buckets.items()})
    return reps

def fiber_count(m, q):
    shapes = Counter()
    for x in range(1, 1 << m):
        rotated = ((x << 1) & ((1 << m)-1)) | (x >> (m-1))
        shapes[x.bit_count(), (x & ~rotated).bit_count()] += 1
    dp = Counter({(m, 0): 1})
    for _ in range(q):
        nd = Counter()
        for (a,b), v in dp.items():
            for (c,d), u in shapes.items():
                if a+c <= 10 and b+d <= 3:
                    nd[a+c,b+d] += v*u
        dp = nd
    return sum(v for (a,b),v in dp.items() if a == 10)

all_reps = {0: {(1,)}}
for q in range(1, 4):
    all_reps[q] = quotient_cover(q)
print("m q | fiber assignments per fixed support | raw source templates | selected target templates before affine deduplication")
for m in range(4, 11):
    for q in range(4):
        f = fiber_count(m, q)
        if f:
            raw = sum(comb(Q-1, q) for Q in moduli(q) if Q > q)
            print(m, q, f, f*raw, f*len(all_reps[q]))
```
