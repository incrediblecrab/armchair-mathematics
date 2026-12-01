```python
from math import comb
from fractions import Fraction
from functools import cache

def single_line(n, h):
    q, r = n-h, n-3
    def rk(a, b):
        return a+b-3 + min(3, min(2, h-a) + q-b)
    flats = sorted(((a,b) for a in range(h+1) for b in range(q+1)
                    if (a == h or rk(a+1,b) > rk(a,b))
                    and (b == q or rk(a,b+1) > rk(a,b))),
                   key=lambda ab: sum(ab))
    F = {}
    for a,b in flats:
        k = rk(a,b)
        if k == 0:
            assert (a,b) == (0,0)
            F[a,b] = [1]
            continue
        p = [0]*(k+1)
        for (i,j), v in F.items():
            if i > a or j > b:
                continue
            d = k-rk(i,j)
            c = -(-1)**d * comb(a,i)*comb(b,j)
            for s,z in enumerate(v):
                for l in range(d+1):
                    p[s+l] += c*z
        F[a,b] = p
    H = [0]*(r+1)
    for (i,j), v in F.items():
        d = r-rk(i,j)
        c = (-1)**d * comb(h,i)*comb(q,j)
        for s,z in enumerate(v):
            H[s+d] += c*z
    assert H.pop() == 0 and H == H[::-1]
    assert H[0] == comb(n-1,3)-comb(h,3)
    residual = H[:]
    G = []
    for j in range((r-1)//2+1):
        z = residual[j]
        G.append(z)
        for k in range(r-2*j):
            residual[k+j] -= z*comb(r-1-2*j,k)
    assert not any(residual)
    return tuple(G), H

@cache
def eulerian(k):
    if k <= 1:
        return (1,)
    p = (0,) + eulerian(k-1) + (0,)
    return tuple((i+1)*p[i+1]+(k-i)*p[i] for i in range(k))

def uniform_H(n,r):
    p = [comb(n-1,r-1)] + [0]*(r-1)
    for j in range(r-1):
        c = comb(n,j)*comb(n-j-1,r-j-1)
        for s,a in enumerate(eulerian(j)):
            for l in range(1,r-j):
                p[s+l] += c*a
    return p

def scaled_eval(p,y):
    # denominator(y)^degree * G(-y)
    a,b = y.numerator,y.denominator
    return sum(z*(-a)**i*b**(len(p)-1-i) for i,z in enumerate(p))

def best_cuts(d, ys, bounds):
    best = {0:(0,())}
    for y in ys:
        lo,hi = bounds(y)
        for j in range(d-1,0,-1):
            if (j-1 in best and (lo>0 if j%2==0 else hi<0)):
                cost, prev = best[j-1]
                cand = (cost+y.numerator.bit_length()+y.denominator.bit_length(),prev+(y,))
                if j not in best or cand<best[j]:
                    best[j] = cand
    return best.get(d-1,(None,None))[1]

YS = sorted({Fraction(m)*Fraction(2)**k for m in (1,3,5,7,9,11,13,15)
             for k in range(-22,8)})
for n in range(10,17):
    hs = list(range(3,n-2))
    base, H0 = single_line(n,2)
    assert H0 == uniform_H(n,n-3)
    d, B = len(base)-1, comb(n,2)
    costs = [comb(h,2) for h in hs]
    delta = [tuple(x-b for x,b in zip(single_line(n,h)[0],base)) for h in hs]
    vertices = [base] + [tuple(c*b+B*v for b,v in zip(base,row))
                          for c,row in zip(costs,delta)]
    # Count the relaxed integer histograms that include at least one h>=4.
    ways = [1]+[0]*B
    for c in costs:
        for i in range(c,B+1):
            ways[i] += ways[i-c]
    count = sum(ways)-(B//3+1)
    @cache
    def vertex_bounds(y):
        vals = [scaled_eval(p,y) for p in vertices]
        return min(vals),max(vals)
    @cache
    def integer_bounds(y):
        v0 = scaled_eval(base,y)
        cs = [scaled_eval(p,y) for p in delta]
        lo,hi = [0]*(B+1),[0]*(B+1)
        for c,v in zip(costs,cs):
            for i in range(c,B+1):
                lo[i]=min(lo[i],lo[i-c]+v)
                hi[i]=max(hi[i],hi[i-c]+v)
        return v0+lo[B],v0+hi[B]
    cuts = best_cuts(d,YS,vertex_bounds)
    print("n",n,"target relaxed count",count,"vertex min constant/lead",
          min(p[0] for p in vertices),min(p[-1] for p in vertices),
          "simplex cuts (y=-t)",None if cuts is None else list(map(str,cuts)))
    if cuts is None or min(min(p[0],p[-1]) for p in vertices)<=0:
        cuts = best_cuts(d,YS,integer_bounds)
        print(" integer cuts",None if cuts is None else list(map(str,cuts)))
    if cuts is not None:
        print(" sharp signed integer minima at 0 and cuts",
              [integer_bounds(Fraction(0))[0]]+
              [integer_bounds(y)[0] if j%2==0 else -integer_bounds(y)[1]
               for j,y in enumerate(cuts,1)])
    if n in (10,16):
        print(" single (n-3)-line gamma:",single_line(n,n-3)[0])
```
