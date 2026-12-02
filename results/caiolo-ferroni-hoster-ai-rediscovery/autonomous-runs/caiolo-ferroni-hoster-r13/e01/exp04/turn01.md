```python
from itertools import product
from math import comb
from collections import defaultdict
from functools import cache
import sympy as sp
from sympy.polys.rings import ring

R, Q, S = ring("q,s", sp.ZZ)
one = R.one
types = sorted(product(range(4), range(4), range(2)), key=sum)

@cache
def gaussian(n, k, side):
    if k < 0 or k > n:
        return R.zero
    if k == 0 or k == n:
        return one
    t = (Q, S)[side]
    return gaussian(n-1, k-1, side) + t**k * gaussian(n-1, k, side)

def gamma(delete):
    flags = {}
    for T in types:
        if delete and T == (0, 0, 1):
            continue
        i,j,c = T
        f = {0: one}
        for (u,v,e), previous in flags.items():
            r = u+v+e
            if r == 0 or u > i or v > j or e > c:
                continue
            N = (gaussian(i,u,0) * gaussian(j,v,1)
                 * Q**((c-e)*u) * S**((c-e)*v))
            bit = 1 << (r-1)
            for mask, a in previous.items():
                m = bit | mask
                f[m] = f.get(m, R.zero) + N*a
        flags[T] = f
    h = [flags[3,3,1][m] for m in range(64)]
    for bit in (1,2,4,8,16,32):
        for m in range(64):
            if m & bit:
                h[m] = h[m] - h[m ^ bit]
    g = [R.zero for _ in range(4)]
    for m in range(32):  # stable subsets of ranks 1,...,5 (Theorem 4.9)
        if not (m & (m << 1)):
            k = m.bit_count()
            g[k] = g[k] + h[63 ^ m]
    return g

def at(P, q, s):
    return sum(int(a)*q**i*s**j for (i,j),a in P.items())

def shifted(P, triangular):
    # q=2+u, s=2+v; optionally then replace v by u+v.
    a = defaultdict(int)
    for (i,j), z in P.items():
        for k in range(i+1):
            w = int(z)*comb(i,k)*2**(i-k)
            for l in range(j+1):
                a[k,l] += w*comb(j,l)*2**(j-l)
    if not triangular:
        return a
    b = defaultdict(int)
    for (k,l), z in a.items():
        for t in range(l+1):
            b[k+l-t,t] += z*comb(l,t)
    return b

def cubic_disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def sextic(g):
    return [sum(g[j]*comb(6-2*j,k-j)
                for j in range(4) if j <= k <= 6-j) for k in range(7)]

z = sp.Symbol("s")
for delete in (False, True):
    name = "common-point deletion" if delete else "parallel connection"
    g = gamma(delete)
    D = cubic_disc(g)
    assert all(P.get((j,i),0) == v for P in [*g,D] for (i,j),v in P.items())
    print("\n", name, flush=True)
    for q,s in ((2,2),(2,4)):
        v = [at(P,q,s) for P in g]
        print((q,s), "gamma", v, "H* ascending", sextic(v), "disc", at(D,q,s))
    print("discriminant bidegree", tuple(max(m[i] for m in D) for i in range(2)))
    for tri in (False, True):
        A = shifted(D,tri)
        print("shift", ("q=2+u, s=2+v","q=2+u, s=q+v")[tri],
              "negative/positive coefficients",
              sum(v<0 for v in A.values()), sum(v>0 for v in A.values()),
              "constant", A[0,0])

    for q in (2,3,4,5,7,8,9,11,16,25,32,64,127,256,1024):
        coeff = defaultdict(int)
        for (i,j),a in D.items():
            coeff[j,] += int(a)*q**i
        P = sp.Poly.from_dict(dict(coeff), z, domain=sp.ZZ)
        roots = P.intervals(inf=2, eps=sp.Rational(1,10000))
        gaps = []
        prev = (sp.Integer(2),sp.Integer(2))
        for (lo,hi),mult in roots:
            if lo > prev[1] and P.eval((prev[1]+lo)/2) < 0:
                gaps.append((prev,(lo,hi)))
            prev = (lo,hi)
        if P.eval(prev[1]+1) < 0:
            gaps.append((prev,None))
        print("q", q, "roots in s>=2", roots, "negative gaps", gaps)
        for left,right in gaps:
            n = max(2, int(sp.floor(left[0])))
            if delete:
                k = 2
                while q**k < n:
                    k += 1
                candidates = [q**k, q**(k+1)]
            else:
                p = int(sp.nextprime(n))
                candidates = range(n, int(sp.nextprime(p))+1)
            for s in candidates:
                if right is not None and s > right[1]:
                    break
                if P.eval(s) < 0 and (delete or len(sp.factorint(s)) == 1):
                    v = [at(t,q,s) for t in g]
                    print("WITNESS", name, (q,s), "gamma", v,
                          "H* ascending", sextic(v), "disc", cubic_disc(v), flush=True)
                    break
```
