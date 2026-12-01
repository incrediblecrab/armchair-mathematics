```python
from functools import cache
from fractions import Fraction
from math import comb, gcd, lcm
from sympy import QQ
from sympy.polys.rings import ring

R,u,v = ring("u,v",QQ)
q,s = 2+u,2+v

def gaussians(z):
    rows = [[R.one]]
    for h in range(1,6):
        p = rows[-1]
        rows.append([R.one]+[p[j-1]+z**j*p[j] for j in range(1,h)]+[R.one])
    return rows

G,J = gaussians(q),gaussians(s)
N = []
for h in range(6):
    n = sum((s**j for j in range(h)), R.zero)
    c = [R.one]
    for k in range(1,10):
        c.append((c[-1]*(n-k+1)).quo_ground(QQ(k)))
    N.append([c[k]-sum((J[h][j]*N[j][k] for j in range(h)),R.zero)
              for k in range(10)])

def step(r,low,chow):
    z = [R.zero]*((r-chow)//2+1)
    for k,n,L in low:
        d = r-k
        e = d-chow
        for j,c in enumerate(L):
            w = n*c
            for l in range(e//2+1):
                z[j+l] = z[j+l] + w*((-1)**(d+1+l)*comb(e-l,l))
    return z

@cache
def proper(i,k):
    if i+k==0:
        return [R.one]
    return step(i+k, ((j+l,G[i][j]*comb(k,l),proper(j,l))
                      for j in range(i+1) for l in range(k+1) if (j,l)!=(i,k)),0)

polys = {}
for a in (3,4,5):
    full = []
    for h in range(6):
        low = [(a+l,J[h][l],full[l]) for l in range(h)]
        for i in range(a):
            for k in range(h+a-i):
                n = G[a][i]*sum((J[h][j]*N[j][k]
                                 for j in range(max(0,k+i-a+1),min(k,h)+1)),R.zero)
                if n:
                    low.append((i+k,n,proper(i,k)))
        full.append(step(a+h,low,0))
        if h>=3:
            polys[a,h] = step(a+h,low,1)

# Treat each shifted field monomial as a polynomial in t. Common sign
# cuts for this finite list work for every nonnegative pair (u,v).
def rows(keys):
    pool = set()
    for key in keys:
        gam = polys[key]
        assert all(p.get((0,0),0)>0 for p in gam)
        for m in set().union(*(p.keys() for p in gam)):
            cs = [QQ(p.get(m,0)) for p in gam]
            scale = lcm(*(int(c.denominator) for c in cs))
            a = [int(scale*c) for c in cs]
            div = gcd(*a)
            assert all(c>0 for c in a)
            pool.add(tuple(c//div for c in a))
    return sorted(pool)

def find(keys):
    pool = rows(keys)
    d = len(pool[0])-1
    @cache
    def sign(x):
        n,h = x.numerator,x.denominator
        weights = [(-n)**j*h**(d-j) for j in range(d+1)]
        sign0 = 0
        for row in pool:
            z = sum(a*b for a,b in zip(row,weights))
            sig = (z>0)-(z<0)
            if not sig or (sign0 and sig!=sign0):
                return 0
            sign0 = sig
        return sign0
    for height in (8,16,32,64,96):
        best = [(0,())]+[None]*(d-1)
        for x in sorted({Fraction(n,h) for n in range(1,height+1) for h in range(1,height+1)}):
            sig = sign(x)
            if not sig:
                continue
            for i in range(d-1,0,-1):
                if best[i-1] is not None and sig==(-1)**i:
                    score, cuts = best[i-1]
                    cand = (score+x.numerator+x.denominator,cuts+(x,))
                    if best[i] is None or cand<best[i]:
                        best[i] = cand
        if best[-1] is not None:
            cuts = best[-1][1]
            print("keys",keys,"distinct primitive coefficient polynomials",len(pool),
                  "common negative-t cuts (magnitudes)",tuple(map(str,cuts)),flush=True)
            return True
    print("no strict common cuts up to height 96 for",keys,flush=True)
    return False

for d in (2,3,4):
    keys = sorted(k for k,g in polys.items() if len(g)==d+1)
    if not find(keys):
        for r in sorted(set(map(sum,keys))):
            sub = [k for k in keys if sum(k)==r]
            if not find(sub) and len(sub)>1:
                for k in sub:
                    find([k])
```
