```python
from math import comb
from itertools import combinations
import sympy as sp

def direct(q, m, r):
    # Enumerate labelled closed edge sets; use no flag or gamma recurrence.
    n = q + 1 + m
    wheel = {(0,i) for i in range(1,q+1)}
    wheel.update(tuple(sorted((i,1+i%q))) for i in range(1,q+1))
    clique = set(combinations([0,1,2,*range(q+1,n)],2))
    edges = sorted((wheel | clique) - {(0,1),(0,2),(1,2)})
    top = (1 << len(edges)) - 1
    flats = []
    for A in range(top):
        par = list(range(n))
        def root(i):
            while par[i] != i:
                par[i] = par[par[i]]
                i = par[i]
            return i
        j = 0
        bits = A
        while bits and j < r:
            bit = bits & -bits
            bits ^= bit
            u,v = edges[bit.bit_length()-1]
            u,v = root(u),root(v)
            if u != v:
                par[u] = v
                j += 1
        if j < r and all(A >> e & 1 or root(u) != root(v)
                         for e,(u,v) in enumerate(edges)):
            flats.append((j,A))
    flats.append((r,top))
    flats.sort()
    R,A = zip(*flats)
    N = len(flats)
    up = [[j for j in range(i+1,N) if a & ~A[j] == 0] for i,a in enumerate(A)]
    H = [None]*N
    H[-1] = (1,)
    for i in reversed(range(N-1)):
        mu = [0]*N
        mu[i] = 1
        num = {v:[0]*(R[v]-R[i]+1) for v in up[i]}
        for w in [i,*up[i]]:
            g = R[w]-R[i]
            if w != i:
                num[w][g] += mu[w]
            for v in up[w]:
                mu[v] -= mu[w]
                num[v][g] += mu[w]
        out = [0]*(r-R[i])
        for v,co in num.items():
            assert sum(co) == 0
            g = R[v]-R[i]
            prefix = 0
            for k in range(g):
                prefix += co[k]
                ker = (-1)**(g+1)*prefix
                for l,c in enumerate(H[v]):
                    out[k+l] += ker*c
        H[i] = tuple(out)
    d = r-1
    coeff = H[0]
    assert coeff == coeff[::-1]
    gam = []
    for i in range(d//2+1):
        gam.append(coeff[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(gam)))
    x = sp.symbols("x")
    f = sp.Poly.from_list(list(reversed(coeff)),x,domain=sp.QQ)
    sf = f.sqf_part()
    st = sf.sturm()
    def variations(signs):
        v = [s for s in signs if s]
        return sum(a!=b for a,b in zip(v,v[1:]))
    vminus = variations([sp.sign(p.LC())*(-1)**p.degree() for p in st])
    vzero = variations([sp.sign(p.eval(0)) for p in st])
    vplus = variations([sp.sign(p.LC()) for p in st])
    print("q,m,r",q,m,r,"flat counts",[R.count(i) for i in range(r+1)],
          "H* ascending",coeff,"Gamma ascending",tuple(gam),
          "sqf degree",sf.degree(),"V(-inf),V(0),V(+inf)",(vminus,vzero,vplus),flush=True)
    return tuple(gam)

assert direct(6,1,7) == (70,4208,18157,5127)
assert direct(7,1,7) == (433,25890,109946,30547)
```
