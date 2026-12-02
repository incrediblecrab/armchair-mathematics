```python
from itertools import product
from functools import cache
from collections import defaultdict
from math import comb, factorial
import sympy as sp

# Certify the three proposed common separators for ALL q, not just sampled q.
# A lift step b -> a contributes degree (a-b)(b+e) in q, e <= 3.
# Over any chain this sums to at most (0+3)+(1+3)+(2+3)+(3+3)=18.
# The four increment profiles have degree <= 1, and clearing the
# separator denominator adds <= 4. Thus 23 is a rigorous degree bound.
BOUND = 23

def kernel_basis(q, m):
    @cache
    def gb(a,b):
        if b == 0 or a == b:
            return 1
        return gb(a-1,b-1) + q**b * gb(a-1,b)

    masked = []
    for mask in range(4):
        ds = [0] + [e for e in (1,2) if mask & (1 << (e-1))] + [3]
        F = {}
        for u,a,d in sorted(product(range(3),range(5),ds), key=sum):
            r = u+a+d
            f = [int(r==0)] + [0]*r
            h = [0]*(r+1)
            for (v,b,e), old in F.items():
                if v>u or b>a or e>d:
                    continue
                j = r-v-b-e
                c = (-1)**j * gb(a,b) * q**((a-b)*e)
                if (u,v)==(2,1):
                    c *= m+1
                for i, val in enumerate(old):
                    w = c*val
                    for k in range(i,i+j+1):
                        f[k] -= w
                    h[i+j] += w
            F[u,a,d] = f
        # F=A^{-1}, H*=FT, with A_j=(-1)^j[1+...+x^j], T_j=(-x)^j.
        h = [s+t for s,t in zip(f,h)]
        assert h[9] == 0 and h[:9] == h[:9][::-1]
        g = []
        for i in range(5):
            g.append(h[i]-sum(g[j]*comb(8-2*j,i-j) for j in range(i)))
        masked.append(g)
    return [[sum((-1)**((k^t).bit_count())*masked[t][i] for t in range(4) if (t&k)==t)
             for i in range(5)] for k in range(4)]

def evalhom(g,n,d):
    return sum(c*n**i*d**(4-i) for i,c in enumerate(g))

def data(q):
    B1,B2 = kernel_basis(q,1),kernel_basis(q,2)
    Bdelta = [[v-u for u,v in zip(a,b)] for a,b in zip(B1,B2)]
    ans = {}
    weights = [(1,3,3,6)] + [(0,1,t,2*t+h) for t,h in
                              [(2,0),(0,2),(q+1,0),(0,q+1)]]
    for k,w in enumerate(weights):
        for j,B in enumerate((B1,Bdelta)):
            g = [sum(w[l]*B[l][i] for l in range(4)) for i in range(5)]
            if (q,k,j)==(2,0,0):
                assert tuple(g)==(262144,20136960,170780988,238228952,29916900)
            assert g[0] == q**18*(w[0]-w[1]-w[2]+w[3])
            ans[k,j] = (g[4], -evalhom(g,-q,1), evalhom(g,-q,q+2),
                        -evalhom(g,-1,10), g[0])
    return ans

def interpolate(vals):
    # Standard monomial coefficients in X=q-2, using exact Newton interpolation.
    p, fall, v = [0]*len(vals), [1], vals[:]
    for j in range(len(vals)):
        c,r = divmod(v[0],factorial(j))
        assert not r
        for i,t in enumerate(fall):
            p[i] += c*t
        fall = [a-j*b for a,b in zip([0]+fall,fall+[0])]
        v = [b-a for a,b in zip(v,v[1:])]
    while len(p)>1 and p[-1]==0:
        p.pop()
    return p

def horner(p,x):
    v=0
    for c in reversed(p):
        v=v*x+c
    return v

X=sp.Symbol("X")
D=[data(2+i) for i in range(BOUND+2)]
checks=defaultdict(list)
exception=[]
for k,j in D[0]:
    for s in range(5):
        seq=[a[k,j][s] for a in D]
        p=interpolate(seq[:-1])
        assert horner(p,BOUND+1)==seq[-1]
        checks[s].append(p)
        if p[0]<=0 or min(p)<0:
            P=sp.Poly.from_list(p[::-1],X,domain=sp.ZZ)
            exception.append((k,j,s,p[0],min(p),P.intervals(inf=0)))
labels=["LC","-G(-q)","(q+2)^4 G(-q/(q+2))","-10^4 G(-1/10)","G(0)"]
for s,ps in sorted(checks.items()):
    coeffs=[c for p in ps for c in p]
    print(labels[s], "count",len(ps),"degrees",[len(p)-1 for p in ps],
          "positive/zero/negative", (sum(c>0 for c in coeffs),coeffs.count(0),sum(c<0 for c in coeffs)),
          "min positive coefficient",min(c for c in coeffs if c>0),
          "min constant",min(p[0] for p in ps))
print("exceptions with exact nonnegative-real root isolations:",exception)
print("q=2 coordinate triangle, signed endpoint evaluations:",D[0][0,0],D[0][0,1])
```
