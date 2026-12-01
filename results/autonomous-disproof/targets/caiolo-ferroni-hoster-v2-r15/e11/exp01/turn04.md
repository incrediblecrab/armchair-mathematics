```python
from functools import lru_cache, reduce
from itertools import combinations
from math import comb, gcd
import sympy as sp

# Look for a rank-independent explanation of the freedom-matroid certificates:
# do their Newton directions lie in the proved real-rooted cone of Cor. 6.11?
# Separately check whether Boolean and dense-uniform limits bound each root.
R = 14
B = 1 << (3 + 2*R + R*(2*R).bit_length())
A = [1, -1]
for n in range(2, R+1):
    A.append(-A[-1]-B*A[-2])
FB = [1]
for n in range(1, R+1):
    FB.append(-sum(comb(n,h)*FB[h]*A[n-h] for h in range(n)))
D = {(d,s):-sum(comb(s,h)*FB[h]*A[d+s-h] for h in range(s+1))
     for d in range(1,R+1) for s in range(R-d+1)}
table = [{} for _ in range(R+1)]

def visit(j, parent, ends):
    for i in range(j+1,R+1):
        L = i-j
        e = ends+(i,)
        low = i-len(e)
        @lru_cache(None)
        def S(p,l):
            if p==i:
                return sum(comb(l,h)*S(v,h)*D[i-v,l-h]
                           for v in range(low,i) for h in range(l+1))
            return sum(comb(L,h)*parent(p-L+1-h,l+L-1+h)
                       for h in range(max(0,p-L+1-j),
                                      min(L,p-L+1-j+len(ends))+1))
        z = sum(S(p,0)*A[i-1-p] for p in range(low,i))
        g = []
        for _ in range((i-1)//2+1):
            v = (z+B//2)%B-B//2
            g.append(v)
            z = (z-v)//B
        assert z==0
        table[i][e] = tuple(g)
        visit(i,S,e)
        S.cache_clear()
visit(0,lambda p,l: FB[l] if p==0 else 0,())

def prim(v):
    c = reduce(gcd,v)
    return tuple(x//c for x in v) if c else tuple(v)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def det(M):
    if not M:
        return 1
    a = [list(row) for row in M]
    n = len(a)
    sign, den = 1,1
    for j in range(n-1):
        k = next((h for h in range(j,n) if a[h][j]),None)
        if k is None:
            return 0
        if k!=j:
            a[j],a[k] = a[k],a[j]
            sign = -sign
        piv = a[j][j]
        for h in range(j+1,n):
            v = a[h][j]
            for u in range(j+1,n):
                a[h][u] = (piv*a[h][u]-v*a[j][u])//den
        den = piv
    return sign*a[-1][-1]

def facets(rays):
    n = len(rays[0])
    assert sp.Matrix(rays).rank()==n
    out = set()
    for rows in combinations(rays,n-1):
        f = prim([(-1)**j*det([v[:j]+v[j+1:] for v in rows]) for j in range(n)])
        if not any(f):
            continue
        vals = [dot(f,v) for v in rays]
        if max(vals)<=0:
            f = tuple(-v for v in f)
        elif min(vals)<0:
            continue
        out.add(f)
    return sorted(out)

t = sp.symbols("t")
def poly(g):
    return sp.Poly.from_list(list(reversed(g)),t,domain=sp.ZZ)

q = 1<<96
def boxes(g):
    P = poly(g)
    out = []
    for (a,b),mult in P.intervals(eps=sp.Rational(1,16*q)):
        assert mult==1 and b<0
        l,h = int(sp.floor(a*q)),int(sp.ceiling(b*q))
        out.append((l,h))
    assert len(out)==len(g)-1
    return out

@lru_cache(None)
def sign_at(g,P,l,h):
    # Sign at the unique root of P in [l/q,h/q]; signed interval Horner.
    lo = hi = g[-1]
    pw = 1
    for v in reversed(g[:-1]):
        pw *= q
        lo,hi = min(lo*l,lo*h,hi*l,hi*h)+v*pw,max(lo*l,lo*h,hi*l,hi*h)+v*pw
    if lo>0 or hi<0:
        return 1 if lo>0 else -1
    p,f = poly(P),poly(g)
    a,b = sp.Rational(l,q),sp.Rational(h,q)
    if p.gcd(f).count_roots(a,b):
        return 0
    assert a<b
    while True:
        a,b = p.refine_root(a,b,steps=8)
        if not f.count_roots(a,b):
            return int(sp.sign(f.eval(a)))

for r in range(5,R+1):
    d = (r-1)//2
    T = table[r]
    # With only s_r=b_r-1 varying the matroid is U_{r,r+s_r}.
    # Its binom(s_r,j) coefficient C_j satisfies
    # C_j = sum_{k=0}^{r-1-j} binom(r-1-k,j)*p_k, by Prop. 6.10.
    ps = []
    for k in range(r):
        j = r-1-k
        Cj = T[tuple(range(1,k+1))+(r,)]
        ps.append(tuple(v-sum(comb(r-1-h,j)*ps[h][n] for h in range(k))
                        for n,v in enumerate(Cj)))
    dense,boolean = ps[0],T[tuple(range(1,r+1))]
    assert dense[0]==1 and all(p[0]==0 for p in ps[1:])
    rays = sorted(set(prim(p[1:]) for p in ps[1:] if any(p)))
    assert all(v[0]>0 for v in rays)
    fs = facets(rays)
    P = {prim(v):e for e,v in T.items()}
    outside = 0
    first = None
    for g,e in P.items():
        w = tuple(v-g[0]*b for v,b in zip(g[1:],dense[1:]))
        f = next((f for f in fs if dot(f,w)<0),None)
        if f is not None:
            outside += 1
            if first is None:
                first = (e,g,f,dot(f,w))
    # For intermediate roots, their signs at a left bounding root should
    # agree with the sign just before the matching crossing, and vice versa.
    fail = []
    for anchor,orientation in ((dense,1),(boolean,-1)):
        intervals = boxes(anchor)
        bad = [0]*d
        witness = None
        for g,e in P.items():
            for i,(l,h) in enumerate(intervals):
                v = sign_at(g,anchor,l,h)
                if v * orientation * (-1)**(d-i)<0:
                    bad[i] += 1
                    if witness is None:
                        witness = (e,i+1,g)
        fail.append((bad,witness))
    print("r",r,"primitive",len(P),"uniform cone facets",len(fs),
          "outside",outside,"first separator (active tops,g,f,f.w)",first,
          "root-bound failures (dense,Boolean)",fail,flush=True)
    sign_at.cache_clear()
```
