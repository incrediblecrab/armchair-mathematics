```python
from functools import lru_cache
from math import comb
from collections import Counter

M = 31
pair = [sum(1 << j for j in range(5)
            if x >> ((j+1) % 5) & x >> ((j+2) % 5) & 1) for x in range(32)]
mult = [1 << (5 - x.bit_count()) for x in range(32)]
star0 = [x for x in range(32) if x & 6 == 6]

def block(x, k):
    # (columns present everywhere, columns with a valid exceptional row)
    return (M, 0) if not k else (x, pair[x] if k == 1 else pair[x] & x)

def join(a, b):
    d, w = a
    f, v = b
    return d & f, (w & f) | (d & v)

@lru_cache(None)
def wordcount(l, s, p, q, b):
    # p, q and b are alphabet sizes for P-only, Q-only and both.
    return sum(comb(l, i)*comb(l-i, k)*p**i*q**k*b**(l-i-k)
               for i in range(s+1) for k in range(l-s+1))

def up(l, s, P, Q, forced):
    p, q, b = (mult[x | forced] for x in (P, Q, P | Q))
    return wordcount(l, s, p-b, q-b, b)

def fixed_column_counts(P, Q, s, t):
    # Conditional on row 0. Count nonzero star-row words, grouping
    # overlapping translates with the same witnessing column exactly.
    data = []
    for j in range(5):
        bit = 1 << j
        hmask = (1 << ((j+1) % 5)) | (1 << ((j+2) % 5))
        A = N = 1
        H = 0
        for x, k in ((P,s), (Q,t)):
            if not k:
                continue
            z = (16 if j == 0 else 8) if x & bit else 0
            h = mult[hmask | 1] if x & hmask == hmask else 0
            both = z*h//16
            # A: all j; N: all j and no pair; H: one missing j with pair.
            H = H*z**k + A*k*(h-both)*z**(k-1)
            A *= z**k
            N *= (z-both)**k
        data.append((A, N, H))
    return data

def scan(m):
    l = m-1
    per = 16**l
    base = 8*per
    stats = Counter()
    best = {}
    above = []
    for s in range(l//2+1):
        for Q in range(32):
            for P in (range(32) if s else (Q,)):
                if s and P == Q:
                    continue
                X = P & Q
                overlaps = set(join(join(block(P,i), block(Q,l-2*s+i)),
                                    block(X,2*(s-i))) for i in range(s+1))
                if (0,0) in overlaps:
                    continue
                commonD, commonW = block(X,l)
                admissible = [e for e in range(32)
                              if not (e & 6 == 6 and X & 1)
                              and all((pair[e] & d) | (e & w) for d,w in overlaps)]
                if not admissible:
                    continue
                whole = up(l,s,P,Q,0)
                in_star = up(l,s,P,Q,1)
                cols = fixed_column_counts(P,Q,s,l-s)
                kept_bound = []
                for x in range(32):
                    n = 0
                    for j,(A,N,H) in enumerate(cols):
                        hasj = (x >> j) & 1
                        if pair[x] >> j & 1:
                            n += A
                        elif hasj:
                            n += A-N
                        if hasj:
                            n += H
                    kept_bound.append(min(n,per))
                for e in admissible:
                    key = "common" if (pair[e]&commonD)|(e&commonW) else "moving"
                    gain = mult[e]*whole - mult[e|6]*in_star
                    retained_ub = sum(kept_bound[e & x] for x in star0)
                    ub = retained_ub + gain
                    stats[key] += 1
                    stats[key, "above"] += (ub > base)
                    stats[key, "equal"] += (ub == base)
                    item = (ub, s,e,P,Q,retained_ub,gain)
                    if key not in best or item > best[key]:
                        best[key] = item
                    if ub > base:
                        above.append((key,item))
    print("m",m,"target",base,"outside-star seed orbits",dict(stats),
          "best upper bounds (total,s,E,P,Q,keptUB,exactOutside)",best,
          "top unresolved",sorted(above,key=lambda a:-a[1][0])[:3],flush=True)

for m in (4,6,8,12,16,24,32):
    scan(m)
```
