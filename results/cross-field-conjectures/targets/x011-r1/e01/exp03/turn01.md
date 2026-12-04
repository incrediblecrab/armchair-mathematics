```python
from itertools import product, combinations, combinations_with_replacement
from math import comb, isqrt
from fractions import Fraction as F
from collections import Counter
import random

# V|0> = ((p+q)|00>+(p-q)|11>)/sqrt(2)
# V|1> = ((r+s)|01>+(r-s)|10>)/sqrt(2).
# Mix V and SWAP V equally, without sending a flag. The common marginal
# has Bloch linear part diag(pr,qr,pq); offsets cancel in Eq. (61).
def circle(h):
    return h*h-1, 2*h, h*h+1

# Exact unit axes, including independent polar and azimuthal tilts.
axes = [(325,0,0)]
for x,b in [(63,16),(60,25),(56,33),(39,52),(0,65)]:
    for y,z in [(5,0),(-5,0),(0,5),(3,4),(-4,-3)]:
        axes.append((5*x,b*y,b*z))
assert all(sum(a*a for a in v)==325**2 for v in axes)

def classes(m):
    dic = Counter()
    for j in product(*(range(v+1) for v in m)):
        k = tuple(2*a-b for a,b in zip(j,m))
        w = 1
        for a,b in zip(j,m):
            w *= comb(b,a)
        dic[min(k,tuple(-v for v in k))] += w
    return list(dic.items())

rng = random.Random(261112753)
Q = 1 << 30
for m in [(1,1,1,1),(2,1,1,1),(3,1,1,1),(2,2,2,2),
          (7,1,1,1),(6,3,2,1),(13,1,1,1),(12,4,3,1),(31,1,1,1)]:
    n = sum(m)
    beta = F(n*comb(n-1,(n-1)//2),2**(n-1))
    kc = classes(m)
    if n==4:
        tuples = list(combinations_with_replacement(range(len(axes)),4))
    else:
        tuples = sorted({tuple(rng.randrange(len(axes)) for _ in m)
                         for _ in range(1500)}
                        | {(0,0,0,j) for j in range(len(axes))}
                        | {(0,1,2,j) for j in range(len(axes))})
    stat = Counter()
    best = None
    for h in (3,5,9,17,33):
        P,B,C = circle(h)
        for R,H in [(1,1),(24,25)]:
            # H is the denominator of r=R/H. Use one integer denominator.
            D = 325*C*C*H
            vs = [(P*R*C*x,B*R*C*y,P*B*H*z) for x,y,z in axes]
            l2 = [sum(a*a for a in v) for v in vs]
            # Precompute exact Gram entries for the four-vector radical.
            gram = [[sum(a*b for a,b in zip(u,v)) for v in vs] for u in vs]
            den = (1<<n)*D*Q
            for ids in tuples:
                stat["tested"] += 1
                lens = [l2[i] for i in ids]
                if sum(a*b for a,b in zip(m,lens))*beta.denominator**2 <= (D*beta.numerator)**2:
                    stat["moment"] += 1
                    continue
                a,b,c,d = ids
                ab,ac,ad,bc,bd,cd = (gram[i][j] for i,j in combinations(ids,2))
                A,B2,C2,D2 = lens
                lo = err = 0
                for (i,j,k,l),w in kc:
                    v = (i*i*A+j*j*B2+k*k*C2+l*l*D2
                         +2*(i*(j*ab+k*ac+l*ad)+j*(k*bc+l*bd)+k*l*cd))
                    root = isqrt(v*Q*Q)
                    lo += w*root
                    if root*root != v*Q*Q:
                        err += w
                if lo*beta.denominator > den*beta.numerator:
                    print("STRICT HIT",m,h,R,H,ids,[axes[i] for i in ids],
                          "bias lower",F(lo,den),"beta",beta,flush=True)
                    raise SystemExit
                if (lo+err)*beta.denominator > den*beta.numerator:
                    stat["unresolved"] += 1
                else:
                    stat["radical_reject"] += 1
                if len({axes[i] for i in ids})==4 and (best is None or lo*best[1]>best[0]*den):
                    best = (lo,den,err,h,R,H,ids)
    print("blocks",m,"beta",beta,dict(stat),flush=True)
    if best:
        lo,den,err,h,R,H,ids = best
        print("  best four-distinct surviving moment filter, h,r,axes:",
              h,F(R,H),[axes[i] for i in ids],
              "certified optimal-score gap S_C-S in",
              (beta-F(lo+err,den))/(2*n),(beta-F(lo,den))/(2*n),flush=True)
```
