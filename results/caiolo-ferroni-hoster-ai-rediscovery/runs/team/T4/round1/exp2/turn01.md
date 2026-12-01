```python
from functools import cache
from itertools import product
from math import comb
from collections import Counter
import sympy as sp

t = sp.Symbol("t")

@cache
def gauss(q, n, k):
    if k == 0 or k == n:
        return 1
    return gauss(q, n-1, k-1) + q**k * gauss(q, n-1, k)

@cache
def FH(q, c, a, b, R):
    if R == 0:
        return (1,), (1,)
    rows = [[0]*(r+1) for r in range(R)]
    for i, j, k in product(range(c+1), range(a+1), range(b+1)):
        r = i+j+k
        if r >= R:
            continue
        n = gauss(q,c,i)*gauss(q,a,j)*gauss(q,b,k)*q**((c-i)*(j+k))
        f, _ = FH(q, i, min(j,k), max(j,k), r)
        for e, v in enumerate(f):
            rows[r][e] += n*v
    F = [0]*(R+1)
    correction = [0]*(R+1)
    for r, row in enumerate(rows):
        d = R-r
        for e, v in enumerate(row):
            u = (-1)**d * v
            for h in range(d+1):
                F[e+h] -= u
            correction[e+d] += u
    H = [v+w for v,w in zip(F,correction)]
    assert H.pop() == 0
    assert H == H[::-1] and F == F[::-1]
    return tuple(F), tuple(H)

def gamma(H):
    d = len(H)-1
    g = []
    for k in range(d//2+1):
        g.append(H[k] - sum(v*comb(d-2*i,k-i) for i,v in enumerate(g)))
    assert all(H[k] == sum(v*comb(d-2*i,k-i) for i,v in enumerate(g)
                           if i <= k <= d-i) for k in range(d+1))
    return g

def variations(signs):
    s = [u for u in signs if u]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm(g):
    G = sp.Poly.from_list(g[::-1], t, domain=sp.ZZ)
    S = G.sqf_part()
    chain = [S]
    if S.degree():
        chain.append(S.diff())
        while chain[-1].degree() > 0:
            b = chain[-1]
            bp = b if b.LC() > 0 else -b
            r = -chain[-2].prem(bp)
            assert not r.is_zero
            chain.append(r.primitive()[1])
    vm = variations([sp.sign(p.LC())*(-1)**p.degree() for p in chain])
    vz = variations([sp.sign(p.TC()) for p in chain])
    return G.degree(), S.degree(), vm, vz

def mobius_check(q,c,a,b,R):
    coeff = [1]
    for e in [*range(c+a), *range(c,c+b)]:
        coeff = [u-v*q**e for u,v in zip(coeff+[0],[0]+coeff)]
    return (-1)**(R+1)*sum(coeff[:R])

qs = (2,3,5,8,16,64)
shapes = sorted(product(range(1,4),range(1,6),range(1,6)),
                key=lambda z: (z[1]==z[2],z))
hist = Counter()
certs = Counter()
examples = {(2,1,1,5,5),(2,1,1,5,6),(2,1,1,5,7),(2,2,2,3,7)}
for c,a,b in shapes:
    if a > b:
        continue
    for R in range(max(5,c+a+b-2),c+a+b+1):
        for q in qs:
            key = q,c,a,b,R
            H = FH(*key)[1]
            assert H[0] == mobius_check(*key) > 0
            g = gamma(H)
            D,d,vm,vz = sturm(g)
            hist[R] += 1
            certs[D,d,vm,vz] += 1
            if key in examples:
                print("example",key,"H ascending",H,"gamma ascending",g,
                      "(deg G,deg S,V-,V0)",(D,d,vm,vz),flush=True)
            if vm-vz != d or min(g) < 0:
                print("INVESTIGATE",key,"H",H,"G",g,"Sturm",(D,d,vm,vz),
                      "direct H Sturm",sturm(list(H)),flush=True)
                raise SystemExit
print("grid size",sum(hist.values()),"cases by R",sorted(hist.items()))
print("certificate histogram (deg G,deg S,V-,V0):",sorted(certs.items()))
```
