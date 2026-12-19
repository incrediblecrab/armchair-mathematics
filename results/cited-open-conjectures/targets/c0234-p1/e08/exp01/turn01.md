```python
from math import comb, prod
from random import Random
from sympy import Matrix, primerange

m, n = 8, 17

# For minor d, specialize the first L root variables to 1 and the rest
# to 0. The surviving Toeplitz block should have determinant +/-1.
units = []
for d in range(1, n + 1):
    h, r = d // 2, (d + 1) // 2
    L = m - h
    def a(j):
        k = m - j
        return (-1)**k * comb(L, k) if 0 <= k <= L else 0
    M = Matrix(d, d, lambda i, j:
               a(j - i//2) if i % 2 == 0 else int(j == i//2))
    units.append(int(M.det()))
assert all(abs(z) == 1 for z in units)
D = 2*m + sum(2*((d+1)//2) + n*(d//2) for d in range(1, n+1))
print("limiting minors at their unit specializations:", units)
print("per-factor pole budget:", D)

def interpolate_peel(p, pts):
    ts = [t for t, u in pts]
    A = [1]
    for t in ts:
        A = [(a - t*b) % p for a, b in zip(A+[0], [0]+A)]
    c = [0]*m
    for t, u in pts:
        den = t * prod(t-z for z in ts if z != t) % p
        scale = u * pow(den, -1, p) % p
        b = 0
        for j in range(m):
            b = (A[j] + t*b) % p
            c[j] = (c[j] + scale*b) % p
    P = [(-z) % p for z in c] + [1]
    for t, u in pts:
        y = pow(t, -1, p)
        assert sum(z*pow(y,j,p) for j,z in enumerate(c)) % p == u*pow(y,m,p) % p
    orig = (tuple(A), tuple(c))
    rev = []
    for j in range(n, 0, -1):
        if not A[-1] or not P[-1]:
            return None
        if j % 2:
            w = P[-1] * pow(A[-1], -1, p) % p
            P = [(a-w*b) % p for a,b in zip(P,A)]
            assert P.pop() == 0
        else:
            w = A[-1] * pow(P[-1], -1, p) % p
            A = [(a-w*b) % p for a,b in zip(A,[0]+P)]
            assert A.pop() == 0
        rev.append(w)
    assert A == [1] and P == []
    return tuple(reversed(rev)), orig

def check_equation_1(p, w, k):
    L, R = [0]*(k+1), [0]*(k+1)
    seen = [set(), set()]
    for j, z in enumerate(w+w):
        assert z % p
        side = j % 2
        moving, fixed = (L,R) if side == 0 else (R,L)
        seen[side].add(tuple(moving))
        moving[0] = (moving[0] + z) % p
        for i in range(2,k+1):
            rhs = R[0]*L[i-2] if i%4 in (2,3) else L[0]*R[i-2]
            moving[i] = (rhs-fixed[i]) % p
            if i == 2 and side == 0:
                L[1] = L[2]
        assert L[1] == L[2] and R[1] == 0
        assert all((L[i]+R[i]-(R[0]*L[i-2] if i%4 in (2,3) else L[0]*R[i-2])) % p == 0
                   for i in range(2,k+1))
    assert not any(L+R)
    assert [len(s) for s in seen] == [n,n]
    return (len(seen[0]), len(seen[1]), sum(L+R))

miss, counts, examples = [], [], []
for p in map(int, primerange(5, 2200)):
    fibers = {}
    for u in range(p):
        fibers.setdefault(u*(u-1) % p, []).append(u)
    roots = {t: fibers[pow(t,n,p)] for t in range(1,p) if pow(t,n,p) in fibers}
    if len(roots) < m:
        miss.append((p,len(roots),"too few distinct nonzero t"))
        continue
    rng = Random(p)
    for trial in range(1,201):
        pts = [(t,rng.choice(roots[t])) for t in rng.sample(sorted(roots),m)]
        out = interpolate_peel(p,pts)
        if out is None:
            continue
        w,(A,c) = out
        checks = [check_equation_1(p,w,k) for k in (29,30)]
        counts.append((p,trial))
        if len(examples) < 3:
            examples.append((p,pts,A,c,w,checks))
        break
    else:
        miss.append((p,len(roots),"200 unsuccessful tuples"))
print("prime fields certified:",len(counts),"range:",counts[0][0],counts[-1][0],
      "maximum trials:",max(t for p,t in counts))
print("uncertified prime fields below 2200:",miss)
for row in examples:
    print("p, points, A ascending, c ascending, half-word, (distinct L,R,final zero sum) at k=29,30:",row)
```
