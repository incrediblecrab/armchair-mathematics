```python
from itertools import combinations
from math import comb, prod
import numpy as np
import sympy as sp

z = sp.symbols("z")
weights = [(1, 1), (2, 1), (1, 2)]
pairs = list(combinations(range(2, 6), 2))

def mask(pair):
    return sum(1 << (i-1) for i in pair)

def V(s, exception):
    return (0, 2, 3 + int(s == exception), 4, 4)[s.bit_count()]

def compute(a, b, pair):
    f = [a*V(s & 15, mask((3,4))) + b*V(s & 30, mask(pair)) for s in range(32)]
    assert all(f[s]+f[t] >= f[s&t]+f[s|t] for s in range(32) for t in range(32))
    caps = tuple(f[1<<i] for i in range(5))
    shape = tuple(n+1 for n in caps)
    coords = np.indices(shape, dtype=np.int16)
    rank = np.full(shape, f[31], dtype=np.int16)
    for s in range(32):
        np.minimum(rank, f[s]+sum(coords[i] for i in range(5) if not (s>>i)&1), out=rank)
    for s in range(32):
        assert rank[tuple(caps[i] if (s>>i)&1 else 0 for i in range(5))] == f[s]

    flat = np.ones(shape, dtype=bool)
    for i in range(5):
        d = np.diff(rank, axis=i)
        assert np.all((d == 0) | (d == 1))
        sl = [slice(None)]*5
        sl[i] = slice(None, -1)
        flat[tuple(sl)] &= d == 1

    def slack(A,B,C,D):
        A,B,C,D = [1<<(i-1) for i in (A,B,C,D)]
        return (sum(f[s] for s in (A|B,A|C,A|D,B|C,B|D))
                - sum(f[s] for s in (A,B,C|D,A|B|C,A|B|D)))
    slacks = (slack(1,2,3,4), slack(5,2,3,4))
    if pair == (3,4):
        assert slacks == (-a,-b)

    r = f[31]
    ix = [np.nonzero(flat & (rank == k)) for k in range(r+1)]
    F = [np.zeros((len(idx[0]), k+1), dtype=object) for k,idx in enumerate(ix)]
    assert len(F[0]) == len(F[-1]) == 1
    F[0][0,0] = 1
    H = np.zeros(r+1, dtype=object)
    xH = H.copy()
    for k in range(r):
        T = np.zeros(shape+(k+1,), dtype=object)
        T[ix[k]] = F[k]
        # Five binomial transforms give the subflat sums inside each fixed upper flat.
        for axis,cap in enumerate(caps):
            U = np.moveaxis(T,axis,0)
            for n in range(cap,0,-1):
                for h in range(n):
                    U[n] += comb(n,h)*U[h]
        for j in range(k+1,r+1):
            gap = j-k
            D = (-1)**gap*T[ix[j]]
            for v in range(gap+1):
                F[j][:,v:v+k+1] -= D
            if j == r:
                H[gap:] += D[0]
                xH[:k+1] += D[0]
    H += F[r][0]
    xH += F[r][0]
    assert H[-1] == xH[0] == 0 and list(H[:-1]) == list(xH[1:])
    H = tuple(map(int,H[:-1]))
    assert H == H[::-1]
    # Independent constant-term check using the spanning-subset expansion of mu.
    mu = sum((-1)**sum(x)*prod(comb(n,h) for n,h in zip(caps,x))
             for x in np.ndindex(shape) if rank[x] == r)
    assert H[0] == (-1)**r*mu
    p = r-1
    rem = list(H)
    gamma = []
    for i in range(p//2+1):
        c = rem[i]
        gamma.append(c)
        for j in range(p-2*i+1):
            rem[i+j] -= c*comb(p-2*i,j)
    assert not any(rem)
    return tuple(gamma), H, int(flat.sum()), slacks

def variations(signs):
    signs = [s for s in signs if s]
    return sum(s != t for s,t in zip(signs,signs[1:]))

data = {}
for ab in weights:
    for pair in pairs:
        g,H,n,slacks = compute(*ab,pair)
        P = sp.Poly.from_list(list(reversed(g)),z,domain=sp.QQ)
        Q = P.sqf_part()
        chain = Q.sturm()
        v = (variations([sp.sign(q.LC())*(-1)**q.degree() for q in chain]),
             variations([sp.sign(q.eval(0)) for q in chain]))
        print(ab, pair, "flat types", n, "slacks", slacks, "gamma", g,
              "degree/sqf/Sturm", (P.degree(),Q.degree(),v), flush=True)
        if pair == (3,4) or v[0]-v[1] != Q.degree():
            print("  H ascending:", H, flush=True)
        data[ab,pair] = P
    assert data[ab,(2,3)] == data[ab,(2,4)]
    assert data[ab,(3,5)] == data[ab,(4,5)]

def separators(label, polys):
    polys = list(dict.fromkeys(polys))
    d = polys[0].degree()
    roots = [[I for I,m in P.intervals(eps=sp.Rational(1,2**45))]
             for P in polys]
    if not all(len(row)==d and row[-1][1]<0 for row in roots):
        print(label,"not all simple negative")
        return
    cuts, margins = [], []
    for i in range(d-1):
        L = max(row[i][1] for row in roots)
        R = min(row[i+1][0] for row in roots)
        if L >= R:
            print(label,"no certified strict gap",i,L,R)
            return
        choices = [-sp.Integer(2)**e for e in range(-48,24) if L < -sp.Integer(2)**e < R]
        c = max(choices,key=lambda x:min(x/L,R/x)) if choices else (L+R)/2
        cuts.append(c)
        margins.append(min((-1)**(d-i-1)*sp.denom(c)**d*P.eval(c) for P in polys))
    assert min(margins)>0 and all(P.LC()>0 and P.eval(0)>0 for P in polys)
    print(label, "distinct",len(polys),"common cuts",cuts,"minimum signed scaled evaluations",margins)

for ab in weights:
    separators(ab,[data[ab,pair] for pair in pairs])
separators("both rank-12 weight pairs",[P for (ab,pair),P in data.items() if sum(ab)==3])
```
