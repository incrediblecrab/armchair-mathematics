```python
from fractions import Fraction as F
from itertools import product
from functools import lru_cache

# Let nu_i be the six quotient eigenvalues of A+I. The other n-6
# adjacency eigenvalues are -1. The sign extrema argument gives
# 2*nu_2 <= n. Thus the trace certificate reduces to
# (nu_5-1)^2 + (nu_6-1)^2 + n - 2*nu_2 >= 5:
# it implies 2m >= lambda_1^2 + (lambda_2+1)^2.
# Negative eigenvalue counts below -r are monotone in all six weights:
# they equal the negative inertia of I+A(P6)+r*diag(1/w_i).

def minors(w,x):
    h,q=x.numerator,x.denominator
    p=[1,h-q*w[0]]
    for a,b in zip(w,w[1:]):
        p.append((h-q*b)*p[-1]-q*q*a*b*p[-2])
    return p

def above(w,x):
    p=minors(w,x)
    assert p[-1] != 0
    nz=[a for a in p if a]
    return sum((a>0)!=(b>0) for a,b in zip(nz,nz[1:]))

def below(w,x):
    return 6-above(w,x)

ones=(1,)*6
base=(F(6,25),F(4,5))
base_sq=sum((1+r)**2 for r in base)
print("baseline",base,base_sq, "counts below", [below(ones,-r) for r in base])
assert below(ones,-base[0])>=2 and below(ones,-base[1])>=1 and base_sq>F(19,4)

# Find simple rational pairs giving uniform monotone certificates on the
# three single-coordinate rays. The loop order minimizes ray threshold first.
rs=sorted({F(i,j) for j in range(2,33) for i in range(1,j)},
          key=lambda x:(x.denominator,x.numerator))
pairs=sorted(((r,s) for r in rs if F(1,5)<r<F(1,2)
                    for s in rs if F(4,5)<=s and (1+r)**2+(1+s)**2>=5),
             key=lambda p:(max(v.denominator for v in p),sum(v.denominator for v in p)))
assert pairs
rays=[]
for i in range(3):
    for t in range(2,65):
        w=tuple(t if j==i else 1 for j in range(6))
        @lru_cache(None)
        def nbelow(r):
            return below(w,-r)
        ok=next(((r,s) for r,s in pairs if nbelow(r)>=2 and nbelow(s)>=1),None)
        if ok:
            r,s=ok
            print("ray",w,"r,s",str(r),str(s),"sum squares",(1+r)**2+(1+s)**2,
                  "minors at -r and -s",minors(w,-r),minors(w,-s))
            rays.append((t,r,s))
            break
    else:
        raise RuntimeError(("no ray certificate",i))

# Outside this finite box a ray certificate applies by coordinatewise
# monotonicity and path reversal. Inside it, try the weaker baseline bound.
caps=[v[0] for v in rays+rays[::-1]]
box=0
fails=[]
worst=None
for w in product(*(range(1,t) for t in caps)):
    if w>w[::-1]:
        continue
    box+=1
    n=sum(w)
    x=F(4*n-1,8) # n/2 - 1/8
    if above(w,x)>1:
        fails.append(w)
    # Find the tightest value of n/2-nu_2 in this residual box.
    lo,hi=0,256*n
    while hi-lo>1:
        z=(lo+hi)//2
        if above(w,F(2*z+1,512))>=2:
            lo=z
        else:
            hi=z
    a,b=256*n-(2*hi+1),256*n-(2*lo+1)
    if worst is None or a<worst[0]:
        worst=(a,b,w)
print("caps exclusive",caps,"box up to reversal",box,
      "baseline+slack failures",len(fails),fails[:10],
      "closest box slack interval /512",worst)
if not fails:
    print("ALL SIX-CLIQUE PATHS CERTIFIED by stronger trace inequality")

# Look for a single especially short ray certificate with a bigger common
# threshold, and a simple bound on nu_2 for its entire leftover box.
for t in range(2,13):
    axes=[tuple(t if j==i else 1 for j in range(6)) for i in range(3)]
    @lru_cache(None)
    def mincount(r):
        return min(below(w,-r) for w in axes)
    ok=next(((r,s) for r,s in pairs if mincount(r)>=2 and mincount(s)>=1),None)
    if ok:
        print("common certificate",t,tuple(map(str,ok)),
              [([below(w,-v) for v in ok]) for w in axes])
        break
```
