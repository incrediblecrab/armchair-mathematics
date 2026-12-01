```python
from math import comb, lcm
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
import sympy as sp

def gamma(H):
    D = len(H)-1
    H = list(H)
    G = []
    for j in range(D//2+1):
        a = H[j]
        G.append(a)
        for k in range(D-2*j+1):
            H[j+k] -= a*comb(D-2*j,k)
    assert not any(H)
    return tuple(G)

def euler_gamma(r):
    A = [1]
    for k in range(1,r):
        B = [0]*(k+1)
        for i,a in enumerate(A):
            B[i] += (i+1)*a
            B[i+1] += (k-i)*a
        A = B
    return gamma(A)

def model(n,m):
    r = n-3
    def rk(i,j):
        return i+j-3+min(3,min(2,m-i)+n-m-j)
    flats = sorted((rk(i,j),i,j) for i in range(m+1) for j in range(n-m+1)
                   if (i==m or rk(i+1,j)>rk(i,j))
                   and (j==n-m or rk(i,j+1)>rk(i,j)))
    rows = []
    for d,i,j in flats:
        F = [int(d==0)]+[0]*d
        H = [0]*(d+1)
        for e,u,v,A in rows:
            if u>i or v>j:
                continue
            h = d-e
            w = (-1)**h*comb(i,u)*comb(j,v)
            for s,a in enumerate(A):
                H[s+h] += w*a
                for k in range(h+1):
                    F[s+k] -= w*a
        rows.append((d,i,j,F))
        if d==r:
            H = [a+b for a,b in zip(H,F)]
            assert H.pop()==0 and H==H[::-1]
            return gamma(H)

def histograms(n,base,delta):
    def rec(m,B,G):
        yield G
        for k in range(m,n):
            c = comb(k,2)
            if c>B:
                break
            yield from rec(k,B-c,tuple(a+b for a,b in zip(G,delta[k])))
    return list(rec(3,comb(n,2),base))

def fractional_vertices(n,base,delta):
    vs = {base}
    for M in range(3,n):
        U,V = comb(n,2)-comb(M,2),comb(n-M,2)
        ks = range(3,min(M,n-M+1)+1)
        def add(terms):
            v = tuple(Q(b+delta[M][j])+sum(z*delta[k][j] for k,z in terms)
                      for j,b in enumerate(base))
            vs.add(v)
        add([])
        for k in ks:
            add([(k,min(Q(U,comb(k,2)),Q(V,comb(k-1,2))))])
        for k,h in combinations(ks,2):
            a,b,c,d = comb(k,2),comb(h,2),comb(k-1,2),comb(h-1,2)
            det = a*d-b*c
            z,w = Q(U*d-b*V,det),Q(a*V-U*c,det)
            if min(z,w)>=0:
                add([(k,z),(h,w)])
    return [tuple(int(x*lcm(*(v.denominator for v in G))) for x in G) for G in vs]

s = sp.Symbol("s")
for n in range(10,15):
    r = n-3
    base = model(n,0)
    delta = {m:tuple(a-b for a,b in zip(model(n,m),base)) for m in range(3,n)}
    E = euler_gamma(r)
    assert tuple(-v for v in delta[3]) == E
    g = len(E)-1
    P = sp.Poly(sum(v*(-s)**j for j,v in enumerate(E)),s)
    scale = 10**12
    roots = P.intervals(eps=sp.Rational(1,100*scale))
    boxes = [(int(sp.floor(a*scale)),int(sp.ceiling(b*scale))) for (a,b),m in roots]
    assert len(boxes)==g and all(m==1 for _,m in roots)
    assert 0<boxes[0][0] and all(x[1]<y[0] for x,y in zip(boxes,boxes[1:]))
    raw = histograms(n,base,delta)
    verts = fractional_vertices(n,base,delta)
    print("n",n,"Eulerian gamma",E)
    for name,polys in [("raw",raw),("fixed-largest fractional vertices",verts)]:
        assert all(min(G)>0 for G in polys)
        summary = Counter()
        margins = []
        for i,(lo,hi) in enumerate(boxes):
            # Bound (-1)^i Gamma(-s) throughout the isolating interval.
            bounds = []
            for side in (0,1):
                bounds.append([(-1)**(i+j)*scale**(g-j)*
                               ((hi if ((i+j)%2)^side else lo)**j)
                               for j in range(g+1)])
            minratio = None
            for G in polys:
                low = sum(a*b for a,b in zip(G,bounds[0]))
                if low>0:
                    summary["strict expected sign"] += 1
                else:
                    high = sum(a*b for a,b in zip(G,bounds[1]))
                    summary["opposite" if high<0 else "unresolved"] += 1
                ratio = Q(low,scale**g*G[0])
                if minratio is None or ratio<minratio:
                    minratio = ratio
            # Rounded DOWN: integer lower bound for 10^6 times signed Gamma/Gamma(0).
            margins.append((10**6*minratio.numerator)//minratio.denominator)
        print(name,len(polys),dict(summary),"signed relative margins in millionths",margins)
    print(flush=True)
```
