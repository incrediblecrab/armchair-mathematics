```python
from itertools import combinations
from math import comb, gcd

K = 8
B = [[comb(d, k) for k in range(d + 1)] for d in range(K + 1)]
prime = 1_000_000_007

def entry_jets(N, v):
    jets = []
    for n in range(N + 1):
        c = [1]
        for h in range(1, n + 1):
            t = n + 1 - h
            c = [h*x + t*y for x, y in zip(c + [0], [0] + c)]
        m = [0] * (K + 1)
        for k, ck in enumerate(c):
            w, x = ck * v**(n-k), 2*k - n
            for d in range(K + 1):
                m[d] += w
                w *= x
        jets.append(m)
    return jets

def jet_det(A):
    # Store derivatives, so truncated products use the Leibniz binomials.
    prev = [1] + [0]*K
    for s in range(len(A)-1):
        p = A[s][s]
        assert p[0] != 0
        for i in range(s+1, len(A)):
            col = A[i][s]
            for j in range(s+1, len(A)):
                e, row, q = A[i][j], A[s][j], []
                for d, weights in enumerate(B):
                    num = sum(w*(p[k]*e[d-k] - col[k]*row[d-k])
                              for k, w in enumerate(weights))
                    num -= sum(weights[k]*prev[k]*q[d-k] for k in range(1, d+1))
                    a, rem = divmod(num, prev[0])
                    assert rem == 0
                    q.append(a)
                A[i][j] = q
        prev = p
    return A[-1][-1]

def det(A):
    A = [row[:] for row in A]
    prev = sign = 1
    for s in range(len(A)-1):
        if not A[s][s]:
            i = next((i for i in range(s+1, len(A)) if A[i][s]), None)
            if i is None:
                return 0
            A[s], A[i] = A[i], A[s]
            sign = -sign
        p = A[s][s]
        for i in range(s+1, len(A)):
            for j in range(s+1, len(A)):
                A[i][j], rem = divmod(p*A[i][j] - A[i][s]*A[s][j], prev)
                assert rem == 0
        prev = p
    return sign*A[-1][-1]

def principal(m, S):
    return det([[m[i+j] for j in S] for i in S])

def subsets(n):
    return [s for h in range(1, n+1) for s in combinations(range(n), h)]

def gap_screen(m, D):
    signs = [0, 0, 0]  # negative, zero, positive
    first_bad = None
    for S in subsets(4):
        # This principal minor is a polynomial in the gap index of degree <= 2|S|.
        vals = []
        for j in range(2*len(S)+1):
            x = 2*j-D
            loc = [m[d+2]-(2*x+2)*m[d+1]+x*(x+2)*m[d] for d in range(7)]
            vals.append(principal(loc, S))
        dif = []
        while vals:
            dif.append(vals[0])
            vals = [b-a for a, b in zip(vals, vals[1:])]
        for j in range(D):
            a = dif[0]
            signs[1+(a>0)-(a<0)] += 1
            if a < 0 and first_bad is None:
                first_bad = (j, S)
            for h in range(len(dif)-1):
                dif[h] += dif[h+1]
    return signs, first_bad

for r in (16, 20, 24):
    I = list(range(r))
    J = [u + u*u//(r-1) for u in I]
    D = sum(I) + sum(J)
    print("r,D,J:", r, D, J, flush=True)
    for v in (1, 2, 4):
        C = entry_jets(I[-1]+J[-1], v)
        m = jet_det([[C[i+j] for j in J] for i in I])
        if v == 1:
            assert not any(m[1::2])
        g = gcd(*m)
        u = [x//g for x in m]
        pm = [(S, principal(u, S)) for S in subsets(5)]
        counts = [sum(x<0 for _, x in pm), sum(x==0 for _, x in pm),
                  sum(x>0 for _, x in pm)]
        local, bad = gap_screen(u, D)
        print("v:", v, "ordinary (-,0,+):", counts,
              "gap (-,0,+):", local, "first failures:",
              next((S for S,x in pm if x<0), None), bad,
              "m[0..8] mod 1000000007:", [x % prime for x in m], flush=True)
```
