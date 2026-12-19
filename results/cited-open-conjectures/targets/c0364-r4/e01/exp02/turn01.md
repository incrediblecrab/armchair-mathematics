```python
from collections import Counter
from fractions import Fraction
from itertools import accumulate, combinations, islice
from math import lcm, comb
from random import Random

import numpy as np
from scipy.optimize import linprog

seed = 2192104
rng = Random(seed)

def partition(n):
    gaps = [rng.randrange(3) for _ in range(n - 1)]
    return tuple(reversed(tuple(accumulate([0] + gaps[::-1]))))

def tableaux(L, U, N):
    n = len(L)
    mu = tuple(x for x in U if x)
    m = len(mu)
    zero = (0,) * m

    def visit(r, used, prev, rows):
        if r == n:
            assert used == mu
            yield rows
            return
        w = N[r] - L[r]
        caps = [mu[j] - used[j] if j <= r else 0 for j in range(m)]
        for j in range(1, m):
            caps[j] = min(caps[j], used[j-1] - used[j])
        suffix = [0] * (m + 1)
        for j in reversed(range(m)):
            suffix[j] = suffix[j+1] + caps[j]
        if suffix[0] < w:
            return

        # Lower-row prefix through j must fit under the upper prefix through j-1,
        # after accounting for the difference between the two inner row lengths.
        limits = ([L[r-1] - L[r] + sum(prev[:j]) for j in range(m)]
                  if r else [w] * m)
        row = [0] * m
        def fill(j, done):
            if j == m:
                if done == w:
                    R = tuple(row)
                    yield from visit(r + 1, tuple(a+b for a,b in zip(used,R)),
                                     R, rows + (R,))
                return
            lo = max(0, w - done - suffix[j+1])
            hi = min(caps[j], w - done, limits[j] - done)
            for x in range(lo, hi + 1):
                row[j] = x
                yield from fill(j+1, done+x)
        yield from fill(0, 0)
    yield from visit(0, zero, zero, ())

def system(L, U, N):
    n, m = len(L), sum(x > 0 for x in U)
    ij = [(i,j) for i in range(n) for j in range(min(i+1,m))]
    def vec(f):
        return [int(f(i,j)) for i,j in ij]
    E = [vec(lambda i,j: i == r) for r in range(n)]
    E += [vec(lambda i,j: j == k) for k in range(m)]
    h = [b-a for a,b in zip(L,N)] + list(U[:m])
    A = (-np.eye(len(ij), dtype=int)).tolist()
    b = [0] * len(ij)
    for r in range(1,n):
        for k in range(m):
            A.append(vec(lambda i,j: int(i == r and j <= k)
                                     - int(i == r-1 and j < k)))
            b.append(L[r-1] - L[r])
    for r in range(n):
        for k in range(1,m):
            A.append(vec(lambda i,j: int(i <= r and j == k)
                                     - int(i < r and j == k-1)))
            b.append(0)
    return ij, *(np.array(z, dtype=int) for z in (A,b,E,h))

def integralize(values):
    f = [Fraction(float(t)).limit_denominator(100000) for t in values]
    q = lcm(*(t.denominator for t in f))
    return np.array([t.numerator*(q//t.denominator) for t in f], dtype=object), q

def triangle_test(L,U,N,rows):
    ij,A,b,E,h = system(L,U,N)
    T = np.array([[R[i][j] for i,j in ij] for R in rows], dtype=int)
    assert np.all(A @ T.T <= b[:,None]) and np.all(E @ T.T == h[:,None])
    u,v = T[1]-T[0], T[2]-T[0]
    p = len(ij)
    pair = next(((i,j) for i,j in combinations(range(p),2)
                 if u[i]*v[j] != u[j]*v[i]), None)
    if pair is None:
        return "collinear", 0, None

    i,j = pair
    D = int(u[i]*v[j] - u[j]*v[i])
    sign = 1 if D > 0 else -1
    I = np.eye(p,dtype=int)
    s = sign*(v[j]*I[i] - v[i]*I[j])
    t = sign*(u[i]*I[j] - u[j]*I[i])
    # Relative to T[0], s,t are barycentric numerators with denominator |D|.
    objectives = []
    for k in range(p):
        if k not in pair:
            g = abs(D)*I[k] - u[k]*s - v[k]*t
            objectives.extend((g,-g))
    objectives.extend((s,t,-s-t))

    for count,c in enumerate(objectives,1):
        target = int(min(T @ c))
        lp = linprog(c, A_ub=A, b_ub=b, A_eq=E, b_eq=h,
                     bounds=(None,None), method="highs-ds")
        assert lp.success, (L,U,N,lp.message)
        # HiGHS proposes multipliers; only exact integer identities decide.
        z,q = integralize([*lp.ineqlin.marginals,*lp.eqlin.marginals])
        y,w = z[:len(b)],z[len(b):]
        assert all(y <= 0) and np.array_equal(A.T @ y + E.T @ w, q*c)
        lower = b @ y + h @ w
        if lower == q*target:
            continue  # A base tableau attains this exact dual bound.
        x,d = integralize(lp.x)
        assert np.all(A @ x <= d*b) and np.array_equal(E @ x,d*h)
        assert q*(c @ x) == d*lower and c @ x < d*target
        import sympy as sp
        tight = np.vstack((E,A[A @ x == d*b]))
        vertex = sp.Matrix(tight.tolist()).rank() == p
        XR = [[0]*len(rows[0][0]) for _ in L]
        for (r,k),a in zip(ij,x):
            XR[r][k] = int(a)
        return "exterior",count,(d,XR,vertex,c.tolist(),target,int(c @ x))
    return "triangle",len(objectives),(ij[i],ij[j],D)

stats = {n:Counter() for n in (5,6,7)}
seen = set()
best = None
witnesses = 0

while len(seen) < 5000:
    n = rng.randrange(5,8)
    L,U = partition(n),partition(n)
    t = (0,) + tuple(rng.randrange(1,5) for _ in range(n-1)) + (0,)
    N = tuple(L[i]+U[i]+t[i]-t[i+1] for i in range(n))
    triple = L,U,N
    if triple in seen:
        continue
    seen.add(triple)
    S = stats[n]
    S["sampled"] += 1
    if (U[3] == 0 or any(a>b for a,b in zip(L,N))
        or any(a<b for a,b in zip(N,N[1:]))
        or not any(N[i+1]-L[i] >= 2 for i in range(n-1))):
        continue
    S["retained"] += 1
    rows = list(islice(tableaux(L,U,N),4))
    S["base_" + ("4+" if len(rows)==4 else str(len(rows)))] += 1
    if len(rows) != 3:
        continue
    kind,num,cert = triangle_test(L,U,N,rows)
    S[kind] += 1
    S["certified_LP_optima"] += num
    if kind == "triangle":
        key = (n,sum(U),sum(L),triple)
        if best is None or key < best[0]:
            best = key,triple,rows,cert
    if kind == "exterior":
        witnesses += 1
        d,XR,vertex,c,target,scaled_obj = cert
        print("EXTERIOR",triple,"base arrays",rows,"q",d,"qv",XR,
              "vertex",vertex,"separating objective",c,
              "base minimum",target,"objective at qv",scaled_obj,flush=True)
        if d <= 4:
            stretched = [tuple(d*a for a in P) for P in triple]
            total = sum(1 for _ in tableaux(*stretched))
            assert total > comb(d+2,2)
            print("exact stretched count",total,flush=True)

print("seed",seed,"distinct sampled",len(seen),"exterior witnesses",witnesses)
for n,S in stats.items():
    print("rank",n,dict(sorted(S.items())))
if best:
    _,triple,rows,cert = best
    print("smallest certified triangle",triple,"base arrays",rows,
          "zero-based pivot entries and signed determinant",cert)
    print("direct recount M=1,2,3,4",
          [sum(1 for _ in tableaux(*(tuple(M*a for a in P) for P in triple)))
           for M in (1,2,3,4)])
```
