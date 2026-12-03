```python
from itertools import combinations_with_replacement
from math import comb
import numpy as np

def h(s):
    return 3 * (s // 3 - s // 4) - 2 * (s % 3 == 0)

def direct_count(q):
    # Multiply by (1 + z X^g) once per indexed term.
    f = (q - 1) // 2  # -1/2 modulo q
    low = [(0,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1), (0,1,1,1)]
    up = [(1,0,0,0), (1,f,0,0), (1,0,f,0), (1,0,0,f)]
    caps = [q-1]*5 + [4] + [q-1]*3
    assert sum(caps) < 63  # even the count of all subsets fits in int64
    dp = np.zeros((4*q+1,) + (q,)*4, dtype=np.int64)
    dp[0,0,0,0,0] = 1
    for g, cap in zip(low + up, caps):
        for _ in range(cap):
            dp[1:] += np.roll(dp[:-1], g, axis=(1,2,3,4))
    return int(dp[q,0,0,0,0]), int(dp[4*q,0,0,0,0])

def experiment(q):
    C = [comb(q-1, i) for i in range(q)]
    B = [comb(4, i) for i in range(5)]
    F = overlap = 0
    holes = {}
    J = [0]*4
    N = [0]*4
    for x, v, w in combinations_with_replacement(range(q), 3):
        mult = 1 if x == w else 3 if x == v or v == w else 6
        s = x + v + w
        a = tuple(2*i % q for i in (x,v,w))
        b = -sum(a) % q
        j = (b + sum(a)) // q
        admitted = b <= 4
        upper_weight = B[b]*C[a[0]]*C[a[1]]*C[a[2]] if admitted else 0
        central = False
        subtotal = 0
        for t in range(q):
            d, e, f = (x-t) % q, (v-t) % q, (w-t) % q
            L = t + d + e + f
            central |= q < L <= 2*q
            origin = (4-j)*q - L
            if admitted and 0 <= origin < q:
                subtotal += C[origin]*C[d]*C[e]*C[f]*C[t]
        if not central:
            holes[s] = holes.get(s, 0) + mult
        assert (not central) == (s in (q-1,q) and x == v and 4*x > s)
        if admitted and j == 2:
            F += mult
            overlap += mult * central
        if not central:
            assert admitted and j == 2
        if subtotal:
            J[j] += mult
            N[j] += mult * upper_weight * subtotal
    assert F == (5*q*q + 5*q - 14)//2
    assert overlap == F - h(q-1) - h(q)
    lo = (4, (q-5)//2, (q-5)//2, q-1, 2)
    up = (0, q-1, q-1, 2)
    assert sum(lo) == sum(up) == 2*q
    assert all((lo[i]+lo[4]+((q-1)//2)*up[i]) % q == 0 for i in (1,2,3))
    witness_weight = C[4]*C[(q-5)//2]**2*C[2]**2
    assert 0 < witness_weight <= N[2]
    print(f"q={q} F={F} holes(q-1,q)={(holes.get(q-1,0),holes.get(q,0))} "
          f"overlap={overlap} J_by_split={J} N_4q={sum(N)}")
    if q in (5,7,9):
        print(f"  indexed_by_split={N} witness_weight={witness_weight}")
    if q in (5,7):
        result = direct_count(q)
        print(f"  direct group-ring (N_q,N_4q)={result}")
        assert result == (0,sum(N))

for q in (5,7,9,11,13,17,19,23,25,27,31,49):
    experiment(q)
```
