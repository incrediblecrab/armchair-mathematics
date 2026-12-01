```python
from itertools import product
from math import comb
from fractions import Fraction
from functools import lru_cache

@lru_cache(None)
def legs(m, k, b, c, B, C):
    # b single, c full blocks below; B single, C full above.
    if C < c:
        return 0
    e = m-b-c
    w = 0
    for t in range(min(b, C-c)+1):
        f, j = C-c-t, B-b+t
        if 0 <= f <= e and 0 <= j <= e-f:
            w += comb(b,t)*comb(e,f)*comb(e-f,j)*k**j
    return w

@lru_cache(None)
def gamma6(s,k,q):
    # q additional singleton blocks beyond the displayed five blocks
    m = 4 if k > 1 else 0
    N = q + 4-m
    assert (s >= 2 or m) and q >= 0
    T = []
    for a,b,c,h in product(sorted({0,1,s}),range(m+1),range(m+1),range(min(5,N)+1)):
        if b+c > m:
            continue
        n = a+b+k*c+h
        z = int(a>0)+b+c+h
        r = min(6,n,z+1)
        if r == 6:
            continue
        # A point in a new block increases both n and z. A missing
        # point in an occupied block increases only n.
        if (0 < a < s or b) and min(6,n+1,z+1) == r:
            continue
        T.append((r,a,b,c,h))
    T.sort()
    assert T[0] == (0,0,0,0,0)
    dp = [{0:1}]
    f = [1]+[0]*31
    for idx,(r,A,B,C,H) in enumerate(T[1:],1):
        v = {}
        bit = 1 << (r-1)
        for i in range(idx):
            ru,a,b,c,h = T[i]
            if ru >= r or a>A or h>H:
                continue
            w = legs(m,k,b,c,B,C)*comb(s-a,A-a)*comb(N-h,H-h)
            if w:
                for mask,hist in dp[i].items():
                    mask |= bit
                    v[mask] = v.get(mask,0)+w*hist
        dp.append(v)
        for mask,hist in v.items():
            f[mask] += hist
    for bit in (1,2,4,8,16):
        for mask in range(32):
            if bit & mask:
                f[mask] -= f[mask^bit]
    return tuple(sum(f[31^u] for u in range(16)
                     if u.bit_count()==j and not u & (u<<1)) for j in range(3))

def evalnum(g,t):
    p,q = t.numerator,t.denominator
    return g[0]*q*q+g[1]*p*q+g[2]*p*p

tot = []
for origin,degrees in [((2,2,0),(1,4,5)),((1,2,0),(0,4,5)),((2,1,0),(1,0,5))]:
    I = list(product(*(range(d+1) for d in degrees)))
    vals = {i:gamma6(*(o+j for o,j in zip(origin,i))) for i in I}
    D = {}
    for a,b,c in I:
        D[a,b,c] = tuple(sum((-1)**(a+b+c-i-j-k)*comb(a,i)*comb(b,j)*comb(c,k)*vals[i,j,k][l]
                             for i,j,k in product(range(a+1),range(b+1),range(c+1))) for l in range(3))
    for offsets in [(7,9,13),(15,0,37),(0,14,0)]:
        u = tuple(x if d else 0 for x,d in zip(offsets,degrees))
        pred = tuple(sum(comb(u[0],a)*comb(u[1],b)*comb(u[2],c)*w[l]
                         for (a,b,c),w in D.items()) for l in range(3))
        assert pred == gamma6(*(o+x for o,x in zip(origin,u)))
    nonzero = [g for g in D.values() if any(g)]
    tot += nonzero
    print("origin",origin,"grid",len(D),"nonzero",len(nonzero),"base",D[0,0,0],
          "min(g0,g1,g2,-9G(-1/3))",
          tuple(map(min,zip(*(g+(-evalnum(g,Fraction(-1,3)),) for g in nonzero)))))
    bad = [(i,v) for i,v in D.items() if any(v) and evalnum(v,Fraction(-1,3)) >= 0]
    if bad:
        print("nonnegative at -1/3:",bad[:6])

ts = {Fraction(-p,q) for p in range(1,41) for q in range(1,81)}
good = [t for t in ts if max(evalnum(g,t) for g in tot)<0]
print("joint negative tests:",(min(good),max(good),min(good,key=lambda t:t.denominator+abs(t.numerator))) if good else None)
for par in [(37,4,9),(4,1,8),(1,4,8),(2,2,0)]:
    a,b,c = gamma6(*par)
    print("s,k,q",par,"gamma",(a,b,c),"disc",b*b-4*a*c,"H low half",(a,5*a+b,10*a+3*b+c))
```
