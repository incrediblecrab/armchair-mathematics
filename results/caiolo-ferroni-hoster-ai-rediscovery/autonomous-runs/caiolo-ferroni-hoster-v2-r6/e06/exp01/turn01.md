```python
from itertools import product, combinations
from math import gcd
import numpy as np
import sympy as S

x, m = S.symbols("x m")

def columns(s, t, width):
    cols = []
    def add(i, j=None, g=1):
        a = [0]*9
        a[i] = 1
        if j is not None:
            a[j] -= g
        cols.append(tuple(a))
    for path, gain in [([0,2,1],1), ([0,3,4,1],s), ([0,5,6,7,1],t)]:
        for i,j in zip(path,path[1:]):
            add(i,j,gain if j == 1 else 1)
    add(0)
    for j in range(width):
        add(8,0,j)
    return cols

def subset_ranks(cols):
    n = len(cols)
    rank = np.empty(1 << n, dtype=np.int16)
    def visit(i, mask, basis):
        if i == n:
            rank[mask] = len(basis)
            return
        visit(i+1, mask, basis)
        a = cols[i]
        for p,b in basis:
            if a[p]:
                a = tuple(b[p]*u-a[p]*v for u,v in zip(a,b))
                g = gcd(*a)
                if g > 1:
                    a = tuple(u//g for u in a)
        p = next((p for p,u in enumerate(a) if u), None)
        new = basis if p is None else sorted([*basis, (p,a)])
        visit(i+1, mask | (1 << i), new)
    visit(0,0,[])
    return rank

def invert(cols):
    rank = subset_ranks(cols)
    n = len(cols)
    top = (1 << n)-1
    r = int(rank[top])
    ids = np.arange(top+1)
    flat = np.ones(top+1, dtype=bool)
    for i in range(n):
        b = 1 << i
        flat &= ((ids & b) != 0) | (rank[ids | b] > rank)
    parity = np.array([(-1)**i.bit_count() for i in range(top+1)], dtype=np.int32)
    h = np.zeros((top+1,r+1),dtype=object)
    h[top,0] = 1
    for F0 in np.flatnonzero(flat)[-2::-1]:
        F = int(F0)
        free = top ^ F
        supers = np.array([F],dtype=np.int32)
        while free:
            bit = free & -free
            supers = np.concatenate((supers, supers | bit))
            free ^= bit
        N = len(supers)
        gaps = rank[supers] - rank[F]
        D = int(gaps[-1])
        a = np.zeros((N,D+1), dtype=np.int32)
        a[ids[:N],gaps] = parity[:N]
        # Boolean subset sum: row K becomes sum_A (-1)^|A| x^gap(F,F+A),
        # A subset K\F. Grouping by closure gives exactly chi^rev(F,K).
        b = 1
        while b < N:
            v = a.reshape(-1,2,b,D+1)
            v[:,1] += v[:,0]
            b *= 2
        k = np.flatnonzero(flat[supers])[1:]
        assert np.all(a[k].sum(axis=1) == 0)
        B = -np.cumsum(a[k,:-1],axis=1) * (1-2*(gaps[k,None]%2))
        terms = B.astype(object).T @ h[supers[k],:D]
        for j in range(D):
            h[F,j] = sum(terms[i,j-i] for i in range(j+1))
        assert list(h[F,:D]) == list(h[F,:D])[::-1]
    return list(h[0,:r]), int(flat.sum())

def variations(P):
    seq = S.Poly(P,x,domain=S.QQ).sturm()
    def V(signs):
        v = [s for s in signs if s]
        return sum(a!=b for a,b in zip(v,v[1:]))
    return (V([S.sign(q.LC())*(-1)**q.degree() for q in seq]),
            V([S.sign(q.eval(0)) for q in seq]),
            V([S.sign(q.LC()) for q in seq]))

for (s,t), expected in zip(product((1,-1),repeat=2),(18,22,23,24)):
    seed = []
    for w in (2,3):
        h,nf = invert(columns(s,t,w))
        assert h[0] == w*expected
        seed.append(h)
        print("signs,width,flats,H(ascending):", (s,t),w,nf,h,flush=True)
    H = S.expand(sum((a+(m-2)*(b-a))*x**j
                     for j,(a,b) in enumerate(zip(*seed))))
    content, fac = S.factor_list(H,x)
    polys = [S.Poly(f,x) for f,e in fac]
    exc = [content] + [p.LC() for p in polys]
    exc += [p.discriminant() for p in polys]
    exc += [p.resultant(q) for p,q in combinations(polys,2)]
    critical = set()
    for a in exc:
        assert a != 0
        critical.update(f for f,e in S.factor_list(a,m)[1])
    print("factor degrees/multiplicities:", [(p.degree(),e) for p,(_,e) in zip(polys,fac)])
    for f in sorted(critical,key=S.default_sort_key):
        q = S.Poly(f,m)
        print("critical degree, isolations on [2,infty):",q.degree(),
              q.intervals(inf=2,eps=S.Rational(1,100)))
    print("squarefree degree and Sturm(-inf,0,+inf) at 2:",
          S.Poly(H.subs(m,2),x).sqf_part().degree(),variations(H.subs(m,2)),flush=True)
```
