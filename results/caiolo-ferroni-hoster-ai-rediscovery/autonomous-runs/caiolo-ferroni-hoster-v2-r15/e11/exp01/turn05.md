```python
from math import comb
from fractions import Fraction
from collections import defaultdict
import sympy as sp

def flat_columns(b):
    # A flat of type (j,l) restricts to M_j + B_l. Prefix j is the
    # last recursion stage at which its projection was the top flat.
    r = len(b)
    block = [{(0,0): 1}]
    for i,bi in enumerate(b,1):
        col = defaultdict(int)
        for (a,m),v in block[-1].items():
            for h in range(min(bi,i-1-a-m)+1):
                col[a,m+h] += v*comb(bi,h)
        col[i,0] = 1
        block.append(dict(col))
    types = sorted(block[r],key=lambda s:(sum(s),s))
    idx = {s:i for i,s in enumerate(types)}
    cols = []
    for j,l in types:
        col = defaultdict(int)
        for (a,m),v in block[j].items():
            for h in range(l+1):
                col[idx[a,m+h]] += v*comb(l,h)
        assert col.pop(idx[j,l])==1
        assert all(sum(types[s])<j+l for s in col)
        cols.append(dict(col))
    return list(map(sum,types)),cols, sum(block[-1].values())

def literal(rk,cols):
    # Aggregated mu = zeta^{-1}; the columns include all actual subflats
    # with multiplicity, not just one representative of each type.
    mu,H = [],[]
    for t,col in enumerate(cols):
        m = defaultdict(int)
        for u,n in col.items():
            for s,v in mu[u].items():
                m[s] -= n*v
        m[t] = 1
        mu.append(dict(m))
        if not t:
            H.append([1])
            continue
        K = {s:[0]*(rk[t]-rk[s]+1) for s in col}
        for u,n in list(col.items())+[(t,1)]:
            for s,v in mu[u].items():
                if s!=t:
                    K[s][rk[u]-rk[s]] += n*v
        ht = [0]*rk[t]
        for s,coef in K.items():
            d = rk[t]-rk[s]
            # K was chi^rev. Sign twist, then exact division by x-1.
            red = [0]*d
            acc = 0
            for i in range(d,0,-1):
                acc += (-1)**d * coef[i]
                red[i-1] = acc
            assert -acc == (-1)**d*coef[0]
            for i,u in enumerate(H[s]):
                for j,v in enumerate(red):
                    ht[i+j] += u*v
        H.append(ht)
    return H[-1]

def compressed_inverse(rk,cols):
    # Normalized A_d=(-1)^d [d+1]_x/(1+x)^d as a polynomial in t.
    r = rk[-1]
    A = [[1],[-1]]
    for d in range(2,r+1):
        p = [0]*(d//2+1)
        for k,v in enumerate(A[-1]):
            p[k] -= v
        for k,v in enumerate(A[-2]):
            p[k+1] -= v
        A.append(p)
    F = [[1]]
    for u,col in enumerate(cols[1:],1):
        n = rk[u]
        byrank = [[0]*(k//2+1) for k in range(n)]
        for s,weight in col.items():
            w = byrank[rk[s]]
            for j,v in enumerate(F[s]):
                w[j] += weight*v
        top = u==len(cols)-1
        # F*A=1 at proper intervals. At the final top, use H=F*V:
        # after eliminating F_top, a gap d has normalized factor A_{d-1}.
        g = [0]*((n-int(top))//2+1)
        for k,w in enumerate(byrank):
            q = A[n-k-int(top)]
            for j,v in enumerate(w):
                for h,y in enumerate(q):
                    g[j+h] += v*y
        if top:
            return tuple(g)
        F.append([-v for v in g])

def lift(g,r):
    return [sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(g)
                if 0<=i-j<=r-1-2*j) for i in range(r)]

def sign(g,f):
    p,q = f.numerator,f.denominator
    z,qpow = g[-1],q
    for v in g[-2::-1]:
        z = z*p+v*qpow
        qpow *= q
    return (z>0)-(z<0)

def grid_certificate(polys,r):
    d = (r-1)//2
    assert all(len(g)==d+1 and g[0]>0 and g[-1]>0 for g in polys)
    for parts in (4,16,64):
        grid = sorted({-Fraction(parts+j,parts)*Fraction(2)**e
                       for j in range(parts) for e in range(-2*r,10)})
        cuts = []
        want = (-1)**(d-1)
        for f in grid:
            if len(cuts)==d-1:
                break
            if all(sign(g,f)==want for g in polys):
                cuts.append(f)
                want *= -1
        if len(cuts)==d-1:
            return tuple(map(str,cuts))
    return None

old = {
    9:(29092043255605525,7252207187182181705,111166731798882120270,
       235108288630778741360,41022808035250324075),
    11:(60418115535845264860,61879412793642760316650,2745866505629671142382430,
        19409781564822691030180985,25293683459408385052506605,3120052435035879335590910)
}
x = sp.Symbol("x")
for r in (9,11,16,19,25,33,41):
    bs = [
        tuple(1+(2**i) for i in range(1,r+1)),
        tuple(1+(2**(r+1-i)) for i in range(1,r+1)),
        tuple(1+(i%5+1)*3**((i*i+2*i)%7+1) for i in range(1,r+1)),
        tuple(1+(i%3+1)*5**((7*i)%9+1) if i%4 in (0,1) else 1
              for i in range(1,r+1))
    ]
    if r in old:
        layers = {i:j*3**j for j,i in enumerate((2,4,6,r),1)}
        bs.append(tuple(1+layers.get(i,0) for i in range(1,r+1)))
    polys = []
    for b in bs:
        rk,cols,nflats = flat_columns(b)
        g = compressed_inverse(rk,cols)
        polys.append(g)
        if r in old and b==bs[-1]:
            H = literal(rk,cols)
            assert H==lift(g,r) and g==old[r]
            P = sp.Poly.from_list(H[::-1],x,domain=sp.ZZ)
            S = P.sqf_part()
            print("literal inversion",r,"types",len(cols),"flats",nflats,
                  "H through middle",H[:(r+1)//2],"squarefree degree and negative roots",
                  (S.degree(),S.count_roots(-sp.oo,0)),flush=True)
    cuts = grid_certificate(polys,r)
    print("finite stress rank",r,"cases",len(bs),"common rational cuts",cuts,flush=True)
    if cuts is None:
        for i,g in enumerate(polys):
            if grid_certificate([g],r) is not None:
                continue
            P = sp.Poly.from_list(g[::-1],x,domain=sp.ZZ).sqf_part()
            counts = P.degree(),P.count_roots(-sp.oo,sp.oo),P.count_roots(-sp.oo,0)
            print("individual Sturm",bs[i],g,counts,flush=True)
            if counts[1]<counts[0]:
                H = literal(*flat_columns(bs[i])[:2])
                assert H==lift(g,r)
                Q = sp.Poly.from_list(H[::-1],x,domain=sp.ZZ).sqf_part()
                print("independent H",H,"squarefree degree and real roots",
                      Q.degree(),Q.count_roots(-sp.oo,sp.oo),flush=True)
```
