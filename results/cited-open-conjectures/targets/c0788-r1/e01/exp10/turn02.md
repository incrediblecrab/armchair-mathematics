```python
from itertools import product
from math import comb
from random import Random
from collections import Counter
import numpy as np

def profiles(m, e):
    n, b = 4*m, 2*m
    block = {}
    for q, r in product(range(m+1), repeat=2):
        k = q+r
        H = comb(q, 2) + comb(r, 2)
        for t in range(H, k*(m-1)-H+1):
            key = (k, t % n)
            block[key] = block.get(key, 0) | (1 << (q % 2))
    states = [(k, t, mask) for (k, t), mask in block.items()]
    out = []
    for (k1,t1,h1), (k2,t2,h2), (k3,t3,h3) in product(states, repeat=3):
        k0 = n-e-k1-k2-k3
        t0 = -(m*(k1+2*k2+3*k3)+t1+t2+t3) % n
        h0 = block.get((k0, t0), 0)
        if not h0:
            continue
        masks = (h0,h1,h2,h3)
        h = 3 if 3 in masks else 1 << (masks.count(2) % 2)
        out.append(((k1,t1,k2,t2,k3,t3), h))
    Random(0).shuffle(out)
    return out

for m in (2, 4):
    n, b = 4*m, 2*m
    live = np.indices((b,)*6, dtype=np.int16).reshape(6,-1).T.copy()
    initial = len(live)
    core_profiles = profiles(m, 0)
    for tested, (coeff, h) in enumerate(core_profiles, 1):
        y = live @ np.asarray(coeff, dtype=np.int16)
        hit = (y % b == 0) if h == 3 else (y % n == (h-1)*b)
        live = live[~hit]
        if not len(live):
            break

    print(f"n={n}: {initial} distinct cores; {len(core_profiles)} horizontal e=0 profiles;"
          f" {tested} tested; {len(live)} cores without an e=0 witness")
    hist = Counter()
    candidates = []
    if len(live):
        singleton_profiles = profiles(m, 1)
        for row in live.tolist():
            forbidden = set()
            for coeff, h in singleton_profiles:
                y = sum(u*v for u,v in zip(row, coeff))
                if h & 1:
                    forbidden.add(-y % n)
                if h & 2:
                    forbidden.add((-y-b) % n)
                if len(forbidden) == n:
                    break
            hist[tuple(sorted(forbidden))] += 1
            candidates.extend((row, c) for c in range(1,b) if c not in forbidden)
    print("first surviving (a1,s1,a2,s2,a3,s3):", live[:8].tolist())
    print("forbidden c residues -> core count:", dict(hist))
    print("counterexample count and first candidate:", len(candidates), candidates[:1])
```
