```python
from math import comb, factorial, lcm
from sympy import QQ
from sympy.polys.rings import ring

R, t, z = ring("t,z", QQ)

def choose(v, j):
    if isinstance(v, int):
        return R(comb(v, j))
    p = R.one
    for s in range(j):
        p *= v-s
    return p.quo_ground(QQ(factorial(j)))

def compute(q0, n0):
    q, n = t+q0, z+n0
    G = {(0,0): R.one}
    for k in range(1,7):
        for i in range(k+1):
            G[k,i] = G.get((k-1,i-1), R.zero) + q**i*G.get((k-1,i), R.zero)

    # Directly solve H* bar(kappa) = -delta, without the augmented function.
    H = {(0,0): (R.one, R.zero, R.zero)}
    def subflat_sum(k,l,r):
        out = [R.zero for _ in range(3)]
        for (i,j), h in H.items():
            d = r-i-j
            if d <= 0 or i>k or (isinstance(l,int) and j>l):
                continue
            m = G[k,i]*choose(l,j)
            g1 = G.get((k-i,1), R.zero)
            g2 = G.get((k-i,2), R.zero)
            # [x^s] chi_rev for s<d: sum of Mobius numbers of rank-s
            # overflats inside the interval. Below its top these are products
            # of subspace and Boolean intervals.
            mu_sums = [R.one, -g1-(l-j),
                       q*g2 + g1*(l-j) + choose(l-j,2)]
            prefix = R.zero
            for s in range(min(3,d)):
                prefix += mu_sums[s]
                kernel_coeff = (-1)**(d+1)*m*prefix
                for u in range(3-s):
                    out[u+s] += kernel_coeff*h[u]
        return tuple(out)

    for r in range(1,6):
        for i in range(r+1):
            H[i,r-i] = subflat_sum(i,r-i,r)
    h0,h1,h2 = subflat_sum(6,n,6)
    a,b,c = h0,h1-5*h0,h2-3*h1+5*h0
    return a,b,c,b*b-4*a*c

for q0,n0 in [(0,0),(2,0),(2,5)]:
    A,B,C,D = compute(q0,n0)
    print("q=t+%d, n=z+%d" % (q0,n0))
    for name,p in zip("abcD",(A,B,C,D)):
        den = lcm(*(int(v.denominator) for v in p.values()))
        co = {k:int(v*den) for k,v in p.items()}
        qt = max(i for i,j in co)
        nz = max(j for i,j in co)
        print(name, "bidegree",(qt,nz), "denominator",den, "terms",len(co),
              "negative",sum(v<0 for v in co.values()),
              "constant",p.get((0,0),0))
        if q0==0:
            print("  leading q coefficient:",sum(v*z**j for (i,j),v in p.items() if i==qt))
            print("  leading n coefficient:",sum(v*t**i for (i,j),v in p.items() if j==nz))
        if q0==2 and name=="D":
            print("  by z-degree (number of terms, minimum scaled nonzero coefficient):",
                  [(len(row), min(row)) for j in range(nz+1)
                   for row in [[v for (u,s),v in co.items() if s==j]]])
    if (q0,n0)==(2,0):
        assert tuple(p.get((0,0),0) for p in (A,B,C,D)) == (32768,189376,124776,19508629504)
        assert tuple(sum(v for (i,j),v in p.items() if i==0) for p in (A,B,C,D)) == (64512,536512,432268,176299233280)
```
