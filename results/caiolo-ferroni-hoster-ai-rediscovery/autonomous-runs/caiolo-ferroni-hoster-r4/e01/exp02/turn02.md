```python
from itertools import product, combinations_with_replacement
from functools import cache
from math import comb
import numpy as np

def newton(A):
    for i in range(A.ndim):
        B = np.moveaxis(A, i, 0)
        rows = []
        while len(B):
            rows.append(B[0].copy())
            B = B[1:] - B[:-1]
        A = np.moveaxis(np.stack(rows), 0, i)
    return A

def run(r):
    f = []
    for I in range(16):
        s = I.bit_count()
        v = 0 if not I else 2 if s == 1 else 3 if s == 2 and I != 12 else 4
        f.append({6: v+(I & 3).bit_count(), 7: min(7, v+s), 8: 2*v}[r])
    cap = tuple(f[1 << i] for i in range(4))

    @cache
    def rank(k):
        return min(f[I] + sum(k[i] for i in range(4) if not I & (1 << i))
                   for I in range(16))

    # Look for common sign-separating points. q=0 means x=0;
    # q>0 means x=-1/q and t=x/(1+x)^2=-q/(q-1)^2.
    qs = (0, 18) if r == 6 else (0, 18, 4)
    want = {0: 1, 18: -1, 4: 1}
    def geom(q, d):
        return 1 if q == 0 else (q**(d+1) - (-1)**(d+1)) // (q+1)
    weights = {(top, d): np.array([
        want[q]**int(top) * (-1)**(d+1) * geom(q, d-int(top)) for q in qs
    ], dtype=object)[:, None] for top in (False, True) for d in range(1,r+1)}

    reps = ordered = good = 0
    stats = {q: [0, 0, 0, None] for q in qs}
    failures = []
    full_base = None
    # u_i<cap_i fixes that size; u_i=cap_i ranges over all n_i>=cap_i.
    # Both swaps (1,2) and (3,4) preserve f.
    for left, right in product(combinations_with_replacement(range(cap[0]+1),2),
                               combinations_with_replacement(range(cap[2]+1),2)):
        u = left + right
        if rank(u) != r:
            continue
        mult = (1 + (u[0]!=u[1])) * (1 + (u[2]!=u[3]))
        reps += 1
        ordered += mult
        axes = [range(a, a+c) if a == c else (a,) for a,c in zip(u,cap)]
        sites = list(product(*axes))
        shape = tuple(map(len,axes))
        flats = []
        for k in product(*(range(a+1) for a in u)):
            h = rank(k)
            if all(k[i] == u[i] or rank(k[:i]+(k[i]+1,)+k[i+1:]) > h
                   for i in range(4)):
                flats.append((h,k))
        flats.sort()

        @cache
        def weight(i, a, b):
            if a == b or b == 0:
                return 1
            if a != cap[i]:
                return comb(a,b)
            return np.array([comb(n[i],b) for n in sites],dtype=object)

        # F^{-1}_{lk}=(-1)^d [d+1]_x; H=F*(zeta^rev)^sgn.
        # Store q^h F at interior types and sign-adjusted q^(r-1) H at top.
        # At x=0 neither scaling is needed.
        F = []
        for h,k in flats:
            if h == 0:
                P = np.ones((len(qs),len(sites)),dtype=object)
            else:
                grouped = {}
                for (j,l),Q in zip(flats,F):
                    if j >= h or any(b>a for a,b in zip(k,l)):
                        continue
                    w = 1
                    for i,(a,b) in enumerate(zip(k,l)):
                        w = w * weight(i,a,b)
                    d = h-j
                    if d not in grouped:
                        grouped[d] = Q*w
                    else:
                        grouped[d] += Q*w
                P = sum(weights[h==r,d]*Q for d,Q in grouped.items())
            F.append(P)
        certs = [newton(row.reshape(shape)) for row in F[-1]]
        passed = True
        for q,A in zip(qs,certs):
            pos, zero, neg = (int(np.count_nonzero(test))
                              for test in (A>0,A==0,A<0))
            c = int(A.flat[0])
            s = stats[q]
            s[0] += pos
            s[1] += zero
            s[2] += neg
            s[3] = c if s[3] is None else min(s[3],c)
            if neg or c <= 0:
                passed = False
                if len(failures)<8:
                    failures.append((u,q,c,int(A.min())))
        if passed:
            good += mult
        if u == cap:
            full_base = [int(A.flat[0]) for A in certs]
            gamma = {6:(101,3453,6691), 7:(432,33202,157842,47319),
                     8:(6150,951105,8930292,8971321)}[r]
            for q,value in zip(qs,full_base):
                old = (gamma[0] if not q else
                       sum(g*(-q)**i*(q-1)**(r-1-2*i) for i,g in enumerate(gamma)))
                assert value == want[q]*old
        weight.cache_clear()
    print("rank",r,"full-rank chamber representatives",reps,
          "ordered chambers",ordered,"certified ordered",good)
    print("q: [positive,zero,negative Newton coefficients across reps,min constant]",
          stats,"all-large base signed values",full_base,"failures",failures,
          flush=True)

for r in (6,7,8):
    run(r)
```
