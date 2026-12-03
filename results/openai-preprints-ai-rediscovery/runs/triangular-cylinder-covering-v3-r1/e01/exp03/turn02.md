```python
from fractions import Fraction as R
from itertools import product, permutations, combinations
from math import gcd, lcm, prod, isqrt
from functools import lru_cache

V = [v for v in product((-1,1), repeat=3) if prod(v)==1]
E = [v for v in product(range(-2,3), repeat=3)
     if gcd(*v)==1 and next(x for x in v if x)>0]
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def rep(n,k):
    return max(tuple(s*a*b for a,b in zip(v,p))+(s*k,)
               for v in V for p in permutations(n) for s in (-1,1))

cuts = set()
for n in E:
    h = [dot(v,n) for v in V]
    cuts.update(rep(n,k) for k in range(2*min(h)+1,2*max(h)))

def clipped(n,k):
    h = [2*dot(v,n)-k for v in V]
    X = [v for v,d in zip(V,h) if d<=0]
    for i,j in combinations(range(4),2):
        if h[i]*h[j]<0:
            X.append(tuple(R(h[j]*a-h[i]*b,h[j]-h[i]) for a,b in zip(V[i],V[j])))
    D = lcm(*(x.denominator for v in X for x in v))
    return D,[tuple(int(D*x) for x in v) for v in X]

@lru_cache(None)
def invsqrt_bounds(d):
    r = isqrt(d)
    if r*r==d: return R(1,r),R(1,r)
    H = 1<<48
    a = isqrt(H*H//d)
    return R(a,H),R(a+1,H)

def integrate(lines):
    # Integral on [0,1] of the lower envelope of nonnegative affine functions.
    lines = sorted(set(lines))
    live = []
    for a,b in lines:
        if not live or b<live[-1][1]:
            live.append((a,b))
    if len(live)==1: return sum(live[0])/2
    t = {R(0),R(1)}
    for (a,b),(c,d) in combinations(live,2):
        t.add((c-a)/((c-a)+(b-d)))
    t = sorted(t)
    f = [min((1-u)*a+u*b for a,b in live) for u in t]
    return sum((v-u)*(p+q)/2 for u,v,p,q in zip(t,t[1:],f,f[1:]))

def F_bounds(D,X,N,e):
    # F/sqrt(2) = integral min_N span(N.x)/sqrt(2*|e cross N|^2) d(e.x).
    h = [dot(e,x) for x in X]
    lev = sorted(set(h))
    spans = []
    for n in N:
        d = 2*(dot(n,n)*dot(e,e)-dot(e,n)**2)
        if not d: continue
        y = [dot(n,x) for x in X]
        w = []
        for z in lev:
            vals = [R(b) for a,b in zip(h,y) if a==z]
            for i,j in combinations(range(len(h)),2):
                if (h[i]-z)*(h[j]-z)<0:
                    vals.append(R((h[j]-z)*y[i]+(z-h[i])*y[j],h[j]-h[i]))
            w.append(max(vals)-min(vals))
        spans.append((w,invsqrt_bounds(d)))
    sums = [R(0),R(0)]
    for i,(z,Z) in enumerate(zip(lev,lev[1:])):
        for j in (0,1):
            sums[j] += R(Z-z,D**2)*integrate(
                [(w[i]*s[j],w[i+1]*s[j]) for w,s in spans])
    return tuple(sums)

print("whole tetrahedron, F_x/sqrt(2):", F_bounds(1,V,V,(1,0,0)))
rows = []
for r in sorted(cuts):
    n,k = r[:3],r[3]
    side = []
    for s in (1,-1):
        D,X = clipped(tuple(s*a for a in n),s*k)
        bounds = [F_bounds(D,X,V+[n],e) for e in E]
        lo = min(a for a,b in bounds)
        hi,e = min((b,e) for (a,b),e in zip(bounds,E))
        side.append((lo,hi,e))
    rows.append((sum(x[0] for x in side),sum(x[1] for x in side),r,side))
print("orbit count:",len(rows))
print("certified below/equal/above/unresolved:",
      sum(hi<1 for lo,hi,*_ in rows),sum(lo==hi==1 for lo,hi,*_ in rows),
      sum(lo>1 for lo,hi,*_ in rows),
      sum(lo<=1<=hi and not lo==hi==1 for lo,hi,*_ in rows))
for lo,hi,r,side in sorted(rows)[:5]:
    print(r,"sum:",lo,hi,"sides:",side)
above = [row for row in rows if row[0]>1]
print("least strictly greater, enclosing interval:",
      min(row[0] for row in above),min(row[1] for row in above))
```
