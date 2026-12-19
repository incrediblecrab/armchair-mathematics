```python
from collections import Counter
from functools import lru_cache
from math import comb

L = 10000  # Encode q^b z^a as a*L+b, with z=q^p.
def decode(e):
    a = (e+L//2)//L
    b = e-a*L
    assert abs(b)<500
    return a,b

def times_bin(f,h):
    g = f.copy()
    for e,c in f.items():
        g[e+h] -= c
    return Counter({e:c for e,c in g.items() if c})

def numerator(terms,den):
    m = max(len(ds) for _,_,ds in terms)
    f = Counter()
    for sign,shift,ds in terms:
        g = Counter({shift:sign})
        for h in ds+[1]*(m-len(ds)):
            g = times_bin(g,h)
        f.update(g)
    f = Counter({e:c for e,c in f.items() if c})
    if den is not None:
        orig = f.copy()
        q = Counter()
        while f:
            e = max(f)
            assert decode(e)[0]>=decode(den)[0], ("symbolic remainder",dict(f))
            c = -f.pop(e)
            q[e-den] += c
            f[e-den] -= c
            if not f[e-den]:
                del f[e-den]
        assert times_bin(q,den)==orig
        f,m = q,m-1
    return f,m

def differences(v):
    ds = []
    while v:
        ds.append(v[0])
        v = [y-x for x,y in zip(v,v[1:])]
    return ds

def certify(name,terms,den,cut):
    f,m = numerator(terms,den)
    raw = [(a,b,c) for e,c in f.items() for a,b in [decode(e)]]
    b0 = min(b for a,b,c in raw)
    T = [(a,b-b0,c) for a,b,c in raw]
    A,U = max(a for a,i,c in T),max(i for a,i,c in T)
    assert min(a for a,i,c in T)>=0
    print(name,"symbolic monomials, pole order, layer bound, offset range:",
          len(T),m,A,(b0,b0+U))
    # q^(-b0) times the residual has numerator sum c*q^(a*p+i).
    # At every p>=cut, regularity at q=1 follows from the original bracket expression.
    @lru_cache(None)
    def binom(d):
        return comb(d+m-1,m-1) if d>=0 else 0
    def coeff(j,p,r):
        return sum(c*binom((j-a)*p+r-i) for a,i,c in T if a<=j)

    bad = []
    nab = [0,0]
    # At fixed 0<=r<=U, the coefficient is polynomial of degree <=m-1 in p.
    # In the gap put r=U+1+x and p=r+1+y. It is polynomial in x,y
    # of total degree <=m-1, so only mixed differences of that order are needed.
    start = max(cut,U+1)
    assert start==U+1
    for j in range(A+1):
        for r in range(U+1):
            ds = differences([coeff(j,start+s,r) for s in range(m)])
            nab[0] += len(ds)
            bad.extend(("edge",j,r,i,d) for i,d in enumerate(ds) if d<0)
        rows = [differences([coeff(j,U+2+x+y,U+1+x) for y in range(m-x)])
                for x in range(m)]
        for t in range(m):
            ds = differences([row[t] for row in rows[:m-t]])
            nab[1] += len(ds)
            bad.extend(("gap",j,i,t,d) for i,d in enumerate(ds) if d<0)
    print("Newton coefficients tested (edge,gap), negatives, examples:",nab,len(bad),bad[:8])
    neg = []
    for p in range(cut,start):
        top = A*p+U
        poly = [0]*(top+1)
        for a,i,c in T:
            poly[a*p+i] += c
        while poly and not poly[-1]:
            poly.pop()
        for _ in range(m):
            for d in range(1,len(poly)):
                poly[d] += poly[d-1]
            assert poly.pop()==0
        neg.extend((p,i,x) for i,x in enumerate(poly) if x<0)
    print("finite residual tests", (cut,start-1),"negative coefficients",len(neg),neg[:3])

p=L
certify("near (p+2,p,2,1)",[
    (-1,p-1,[p+1,p+3,2*p-2,3*p-1,3*p+1,4*p+2]),
    (1,0,[p-2,p+1,2*p-1,2*p+2,3*p,3*p+1,4*p+2]),
    (1,p-2,[p,p+2,p+3,3*p-1,4*p,4*p+2]),
    (1,p-1,[p,p+3,2*p-2,2*p+1,3*p+1,5*p+1])
],3*p-1,7)
certify("far (p,3,3,2,1)",[
    (-1,0,[4,4,8,p+6,p+10,p+14]),
    (1,2,[3,4,7,p+4,p+10,p+14]),
    (1,1,[3,5,8,p+6,p+8,p+14]),
    (1,0,[4,5,9,p+6,p+10,p+12])
],None,17)
```
