```python
from itertools import combinations_with_replacement, groupby, product
from collections import Counter
from math import factorial, prod
import numpy as np

# Exhaust the smallest allowed exponent, both ranks, all deficient equal
# caps, and every position of the more numerous mark. Ignore the other
# mark: a witness using only the more numerous one already rules out S.
q = 8
INF = 10000

for r in (5, 7):
    hist = Counter()
    profiles = labelled = survivors = 0
    worst = None
    for m in combinations_with_replacement(range(q), r):
        D = sum(q - 1 - x for x in m)
        if not D:
            continue
        # The two mark caps sum to r+2D. The larger is at least bmin.
        bmin = D + (r + 1)//2
        if bmin >= q:
            continue
        profiles += 1
        groups = [len(tuple(g)) for _, g in groupby(m)]
        labelled += factorial(r) // prod(factorial(n) for n in groups) * q**r
        blocks = [list(combinations_with_replacement(range(q), n)) for n in groups]
        Z = np.array([sum(parts, ()) for parts in product(*blocks)], dtype=np.int32)
        Z = Z[Z.sum(axis=1) % 2 == 1]
        M = np.array(m)
        # For a mark (p,alpha), z_j=-p_j for j>0, and
        # z_0=2alpha-1-sum_{j>0}z_j mod q. Both heights occur.
        # The test below is symmetric in the pairs (m_i,z_i), including i=0.
        for h in (0, 1):
            alpha = ((1 + Z.sum(axis=1) + h*q)//2) % q
            live = np.arange(len(Z))
            for s in range(1, bmin+1):
                if not live.size:
                    break
                U = (s * Z[live]) % q
                L = r*q - s
                C = (-s * alpha[live]) % q
                diff = U.sum(axis=1) - (L - 2*C)
                assert np.all(diff % q == 0)
                parity = (diff // q) % 2
                even = np.zeros(len(live), dtype=np.int32)
                odd = np.full(len(live), INF, dtype=np.int32)
                for i in range(r):
                    u = U[:, i]
                    pos = np.where(u <= M[i], u, INF)
                    neg = np.where(q-u <= M[i], q-u, INF)
                    even, odd = np.minimum(even+pos, odd+neg), np.minimum(odd+pos, even+neg)
                # With those differences, all core lengths from B to
                # 2 sum(m)-B of the required parity are attainable.
                ok = np.where(parity, odd, even) <= min(L, 2*sum(m)-L)
                n = int(ok.sum())
                hist[s] += n
                if n and (worst is None or s > worst[0]):
                    j = live[np.flatnonzero(ok)[0]]
                    p = tuple(int(-x % q) for x in Z[j, 1:])
                    worst = (s, m, bmin, p, int(alpha[j]))
                live = live[~ok]
            survivors += len(live)
            if live.size and survivors == len(live):
                j = live[0]
                print("FIRST SURVIVING HEAVY MARK (not yet a counterexample):",
                      r, m, bmin, tuple(map(int, (-Z[j, 1:]) % q)), int(alpha[j]))
    print(dict(q=q, r=r, deficient_cap_profiles=profiles,
               labelled_core_and_heavy_mark_positions=labelled,
               symmetry_reduced_cases=sum(hist.values())+survivors,
               first_successful_mark_count=dict(sorted(hist.items())),
               no_witness_through_bmin=survivors,
               latest_first_witness_example=worst))
```
