```python
from itertools import combinations
from math import comb, gcd, lcm
import numpy as np

def census(s):
    h = 4*s + 5
    m, n = s*h, 2*s*h
    L, J = m-s, 4*s+1
    lengths = (L, L, L, L, J)
    r = (0, 1, 0, 1, 0)
    b0 = 2*comb(L, 2) + comb(2*s, 2) + L//2
    assert b0 % s == 0
    starts = ((b0//s - 1) % m, 0, 0, 0, 0)
    assert lcm(2, n//gcd(h, n)) == 2*s

    # Coefficients for fibres 1,2,5, by (cardinality, parity, height).
    shape = (n+1, 2, n)
    U = np.zeros(shape, dtype=np.int64)  # occupancy vectors
    F = np.zeros(shape, dtype=object)    # subsets of distinct points
    c = [comb(L, i) for i in range(L+1)]
    d = [comb(J, i) for i in range(J+1)]
    for i in range(L+1):
        for j in range(L+1):
            for e in range(min(J, n-i-j)+1):
                key = (i+j+e, j % 2, (i+(h-1)*j) % n)
                U[key] += 1
                F[key] += c[i]*c[j]*d[e]

    I, K = np.indices((L+1, L+1)).reshape(2, -1)
    size, parity = n-I-K, K % 2
    weights = np.array([c[i]*c[j] for i,j in zip(I,K)], dtype=object)
    ex = []
    for i,j in combinations(range(4), 2):
        k = [0,0,0,0,2*s]
        k[i] = k[j] = L
        p = sum(x*y for x,y in zip(k,r))
        assert p % 2 == 0
        b = p//2 + sum(x*a + x*(x-1)//2 for x,a in zip(k,starts))
        D = -b % m
        W = sum(x*(l-x) for x,l in zip(k,lengths))
        if (i,j) == (0,1):
            assert (D, W-D) == (m-s, -2*s)
        ex.append((i,j,W<D))

    extrema = {}
    def record(label, x, uv):
        if label not in extrema:
            extrema[label] = [x,uv,x,uv]
        else:
            t = extrema[label]
            if x < t[0]: t[:2] = [x,uv]
            if x > t[2]: t[2:] = [x,uv]

    cases = only_exceptional = failures = 0
    for u in range(2,n):                 # (0,u) distinct from (0,0),(0,1)
        for v in range(n):
            if v == h-1: continue        # (1,v) distinct from (1,h-1)
            ys = (1,h-1,u,v)
            y = (-u*I-v*K) % n
            A = int(U[size,parity,y].sum())
            B = int(F[size,parity,y] @ weights)
            admiss_ex = [miss for i,j,miss in ex if L*(ys[i]+ys[j]) % n == 0]
            V = len(admiss_ex)
            E = sum(admiss_ex)*d[2*s]    # quotient subsets in missed occupancies
            assert V >= 1 and A >= V and B >= V*d[2*s]
            only_exceptional += (A == V)
            failures += (B == E)
            cases += 1
            record("nonexceptional occupancies", A-V, (u,v))
            record("weighted B-E", B-E, (u,v))
    print("s,m,n,L,J,a1 =", (s,m,n,L,J,starts[0]))
    print("cases, only-exceptional, B=E:", cases, only_exceptional, failures)
    for label, t in extrema.items():
        print(label, "min,argmin,max,argmax:", *t)

for s in (1,2):
    census(s)
```
