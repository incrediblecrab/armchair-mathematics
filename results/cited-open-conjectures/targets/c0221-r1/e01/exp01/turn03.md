```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict
from math import lcm
import random
import numpy as np

P = 65537

@lru_cache(None)
def comps(d, n):
    if n == 1:
        return ((d,),)
    return tuple((i,) + b for i in range(d+1) for b in comps(d-i, n-1))

def bm(s):
    f, g, L, shift, old = [1], [1], 0, 1, 1
    for i, x in enumerate(s):
        delta = (x + sum(f[j]*s[i-j] for j in range(1,L+1))) % P
        if not delta:
            shift += 1
            continue
        prev = f[:]
        mult = delta * pow(old,-1,P) % P
        f += [0]*max(0, shift+len(g)-len(f))
        for j,y in enumerate(g):
            f[j+shift] = (f[j+shift]-mult*y) % P
        if 2*L <= i:
            L, g, old, shift = i+1-L, prev, delta, 1
        else:
            shift += 1
    while len(f)>1 and f[-1]==0:
        f.pop()
    return f

def integral_pade(seq, h):
    # Numerator degree <= h is only a guess; the full identity is checked below.
    f = bm([x%P for x in seq])
    u = len(f)-1
    assert u <= h
    if not u:
        return [1]
    inds = range(h+1,h+1+u)
    M = [[seq[i-j] for j in range(1,u+1)] for i in inds]
    err = [-seq[i] for i in inds]
    Mmod = np.array([[x%P for x in row] for row in M], dtype=np.int64)
    A = np.column_stack((Mmod,np.eye(u,dtype=np.int64)))
    for i in range(u):
        j = i + int(np.flatnonzero(A[i:,i])[0])
        A[[i,j]] = A[[j,i]]
        A[i] = A[i]*pow(int(A[i,i]),-1,P)%P
        col = A[:,i].copy()
        col[i] = 0
        A = (A-col[:,None]*A[i])%P
    inv = A[:,u:]
    assert np.array_equal(inv@Mmod%P,np.eye(u,dtype=np.int64))
    ans, power = [0]*u, 1
    for _ in range(180):
        if not any(err):
            assert [x%P for x in [1]+ans] == f
            return [1]+ans
        digits = (inv@np.array([x%P for x in err],dtype=np.int64))%P
        digits = [int(x) if x<=P//2 else int(x)-P for x in digits]
        ans = [x+power*y for x,y in zip(ans,digits)]
        rem = [x-sum(m*y for m,y in zip(row,digits)) for x,row in zip(err,M)]
        assert all(x%P==0 for x in rem)
        err = [x//P for x in rem]
        power *= P
    raise ArithmeticError("integer denominator not reconstructed")

def test(n,h):
    r = (0,1,3,6,10)[:n]
    d, H = n*(n-1)//2, lcm(*range(1,n+1))
    C = comps(d,n)
    I = {a:i for i,a in enumerate(C)}
    std = I[tuple(range(n))]
    # q=H*t. At zero use h_i(z_i,...,z_n), with leading term z_i^i.
    # H*h_i(tail) = sum_k F[i,k]*p_k, by the generating series and Newton.
    F = {}
    for i in range(1,n+1):
        f = defaultdict(int)
        for s in range(i):
            for J in combinations(range(i-1),s):
                for k in range(1,i-s+1):
                    for b in comps(i-s-k,n):
                        z = list(b)
                        for j in J:
                            z[j] += 1
                        f[k,tuple(z)] += (-1)**s*(H//(i-s))
        F[i] = [(k,z,c) for (k,z),c in f.items() if c]
    tri = []
    for col,a in enumerate(C):
        i = next((j+1 for j in range(n) if a[j]>j),None)
        if i is None:
            assert col == std
            tri.append(([],[]))
            continue
        shift = list(a)
        shift[i-1] -= i
        const, slope = defaultdict(int), defaultdict(int)
        for k,z,c in F[i]:
            b = [v+w for v,w in zip(shift,z)]
            for j in range(n):
                b[j] += k
                idx = I[tuple(b)]
                b[j] -= k
                const[idx] += c
                slope[idx] += c*(r[j]+11*b[j])
        assert const.pop(col)==H and all(x==0 or (v<col and x==H) for v,x in const.items())
        tri.append(([v for v,x in const.items() if x],[(v,x) for v,x in slope.items() if x]))
    series = []
    for k in range(2*h+9):
        old = series[-1] if series else [0]*len(C)
        v = [0]*len(C)
        v[std] = int(k==0)
        for j,(tail,slope) in enumerate(tri):
            if j != std:
                v[j] = -sum(v[z] for z in tail)-sum(c*old[z] for z,c in slope)
        series.append(v)
    rng = random.Random(901)
    proj = [rng.randrange(1,1000) for _ in C]
    seq = [sum(x*y for x,y in zip(proj,v)) for v in series]
    den = integral_pade(seq,h)
    poly = []
    for i in range(h+1):
        out = [0]*len(C)
        for j,c in enumerate(den[:i+1]):
            if c:
                out = [x+c*y for x,y in zip(out,series[i-j])]
        poly.append(out)
    assert poly[0][std]==1 and any(poly[-1])
    # Independent verification: apply EVERY original lowering order, using
    # neither the triangular combinations nor any modular reduction.
    checked = 0
    for k in range(1,d+1):
        for b in comps(d-k,n):
            terms = []
            for j in range(n):
                a = list(b)
                a[j] += k
                terms.append((I[tuple(a)],H*(r[j]+11*b[j])))
            prev = 0
            for v in poly:
                assert prev + sum(v[z] for z,c in terms)==0, (n,k,b)
                prev = sum(c*v[z] for z,c in terms)
            assert prev==0
            checked += 1
    print("n",n,"q scale",H,"normalizing column",std,"kernel degree",h,
          "normalized-coordinate degree",len(den)-1,"nonzero polynomial coordinates",
          sum(any(x) for x in zip(*poly)),"integer coefficient identities verified",
          checked*(h+2),"max coefficient bits",max(abs(x).bit_length() for v in poly for x in v),
          flush=True)

for n,h in [(4,17),(5,62)]:
    test(n,h)
```
