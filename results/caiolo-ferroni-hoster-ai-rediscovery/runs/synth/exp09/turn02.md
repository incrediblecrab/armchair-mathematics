```python
from itertools import product, combinations
from functools import cache
from fractions import Fraction
from math import comb, factorial
from time import monotonic

# Complete graphic base K_n. The four marked vertices are u,v,a,b, in that order.
P = [p for p in product(range(4), repeat=4)
     if p[0] == 0 and all(p[i] <= 1+max(p[:i]) for i in range(1,4))]
s = {p: max(p)+1 for p in P}
up = {p: [q for q in P if all(p[i] != p[j] or q[i] == q[j]
                               for i in range(4) for j in range(i))] for p in P}
axes = [(0,1), (2,3), (0,2)]
sides = [(0,1), (1,2), (0,2)]

def forest(p, I):
    z = list(p)
    for i in I:
        a,b = (z[j] for j in axes[i])
        if a == b:
            return False
        z = [a if v == b else v for v in z]
    return True

@cache
def ways(b,h,k):
    if k < 0 or k > h:
        return 0
    return 1 if h == 0 else (b+k)*ways(b,h-1,k)+ways(b,h-1,k-1)

# Arrangement ranks: 0; four point classes (last side split by balance);
# three side lines; all transversal lines; full span. Each transversal line
# has a normal with all 3 coordinates nonzero, so its row matroid is U_2,3.
ar = (0,1,1,1,1,2,2,2,2,3)
support = [(), sides[0], sides[1], sides[2], sides[2],
           *sides, (0,1,2), (0,1,2)]
delta = {(p,f): max(len(I) for l in range(ar[f]+1)
                      for I in combinations(support[f],l) if forest(p,I))
         for p in P for f in range(10)}

def incidence(m,k):
    assert m >= 2 and 0 <= k <= m
    size = [1,m,m,k,m-k,1,1,1,3*m*m-2*m*k,1]
    J = {0: {j:a for j,a in enumerate(size) if a}, 9:{9:1}}
    for f,side,lines in [(1,5,2*m-k),(2,6,2*m-k),(3,7,m),(4,7,2*m)]:
        if size[f]:
            J[f] = {f:1, side:1, 8:lines, 9:1}
    for f in (5,6,7,8):
        J[f] = {f:1,9:1}
    assert sum(size[f]*J[f][8] for f in (1,2,3,4) if size[f]) == 6*m*m-3*m*k
    return J

def gamma(c):
    d = len(c)-1
    g = []
    for i in range(d//2+1):
        g.append(c[i]-sum(a*comb(d-2*j,i-j) for j,a in enumerate(g)))
    return g

def compute(n,m,k):
    J = incidence(m,k)
    types = [(p,f) for p in P for f in J
             if all(delta[p,g] > delta[p,f] for g in J[f] if ar[g] == ar[f]+1)
             and all(1+delta[q,f] > delta[p,f] for q in up[p] if s[q] == s[p]-1)]
    off = {(p,f):s[p]-1-delta[p,f] for p,f in types}
    suc = {(p,f):[(q,g,J[f][g]) for q,g in types if q in up[p] and g in J[f]]
           for p,f in types}
    r,H = n-1,n-4
    W = 2+r*(1+(comb(n,2)+3*m).bit_length())
    X = 1 << W
    U = {t:[None]*(H+1) for t in types}
    for d,h,t in sorted((h+off[t],h,t) for t in types for h in range(H+1)):
        v = [0]*d
        for q,g,mult in suc[t]:
            w = q,g
            j = off[w]
            V = U[w]
            for a in range(min(h,d-j-1)+1):
                v[a+j] += (mult*ways(s[q],h,a))*V[a]
        z = sum((a << (W*(d-i+1)))-a for i,a in enumerate(v) if a)
        U[t][h] = (1 << (W*d))-z//(X-1)
    val = (-1)**r * U[((0,1,2,3),0)][H]
    c = [(val >> (W*i)) & (X-1) for i in range(r)]
    assert val >> (W*r) == 0 and c == c[::-1] and min(c) > 0
    return gamma(c)

def lin(weights,gs):
    return [sum(a*b for a,b in zip(weights,col)) for col in zip(*gs)]

def sgn(g,p,q):
    a,b = g[-1],1
    for v in reversed(g[:-1]):
        b *= q
        a = b*v-p*a
    return (a>0)-(a<0)

def sep(gs):
    out = [Fraction(0)]
    sign = 1
    assert all(g[0] > 0 for g in gs)
    for e in range(-130,21):
        for i in range(32,64):
            p,q = i << max(0,e), 32 << max(0,-e)
            if all(sgn(g,p,q) == -sign for g in gs):
                out.append(Fraction(p,q))
                sign *= -1
    return out

# A chain of added flats has at most one point and one line. For each
# side, the numbers of point-transversal flags total 2m^2-mk. Closure
# tests depend only on side/transversal type, not on multiplicities.
# Hence every flag count, and gamma, is affine in k and quadratic in m
# on k=0 and k=m. Use the nonnegative Newton basis at m=3 on both rays.
for n in (7,75):
    start = monotonic()
    rays = []
    for balanced in (False,True):
        samples = [compute(n,m,m if balanced else 0) for m in (3,4,5)]
        rays.append([lin(w,samples) for w in ((1,0,0),(-1,1,0),(1,-2,1))])
    def predict(m,k):
        v = [lin((1,m-3,comb(m-3,2)),R) for R in rays]
        num = lin((m-k,k),v)
        assert all(t%m == 0 for t in num)
        return [t//m for t in num]
    assert predict(7,3) == compute(n,7,3)
    print("K",n,"gamma(3,0) and gamma(3,3):",
          [R[0] if n==7 else (R[0][0],R[0][-1]) for R in rays],flush=True)
    family = rays[0]+rays[1]
    print("Newton component constant terms / (n-1)!:",
          [str(Fraction(g[0],factorial(n-1))) for g in family],flush=True)
    if n==7:
        print("all six Newton gamma vectors:", family,flush=True)
    S = sep(family)
    print("common sign-changing gaps:",len(S)-1,"of",len(family[0])-1,
          "seconds:",round(monotonic()-start,2),flush=True)
    if len(S) == len(family[0]):
        print("witness t (argument -t):",[str(x) for x in S],flush=True)
    else:
        for m,k in ((3,0),(3,1),(3,2),(3,3),(100,50),(10**10,10**10)):
            print("m,k,gaps:",m,k,len(sep([predict(m,k)]))-1,flush=True)
```
