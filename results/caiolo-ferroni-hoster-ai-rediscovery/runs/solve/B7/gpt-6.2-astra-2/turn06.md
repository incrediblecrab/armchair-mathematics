```python
# For a complete multipartite graph, contracting a connected vertex block
# of size >1 makes it universal. Thus all upper intervals are again graphic
# matroids of complete multipartite graphs. Count contractions exactly.
import math, numpy as np, sympy as sp
from itertools import product
from functools import lru_cache as memo
from collections import Counter
C=math.comb
@memo(None)
def fib(d):
    return [(-1)**i*C(d-i,i) for i in range(d//2+1)]
@memo(None)
def stir(n,k):
    if k==0 or k>n:return int(n==k)
    return stir(n-1,k-1)+k*stir(n-1,k)
@memo(None)
def mono(n): # forbid singleton and nonsingleton blocks of one given color
    # coefficient of z^n/n! in exp(-u(exp(z)-1)).
    return [(k,(-1)**k*stir(n,k)) for k in range(n+1) if stir(n,k)]
@memo(None)
def mixed(rem,s):
    # Number of partitions of these named vertices into m connected blocks;
    # every leftover non-universal vertex must lie in a mixed block.
    tot=sum(rem)+s
    a=Counter({(0,0):1})
    for n in rem:
        b=Counter()
        for (i,j),v in a.items():
            for d in range(n+1):
                for k,mu in mono(d):
                    b[i+d,j+k]+=v*C(n,d)*mu
        a=b
    p=[0]*(tot+1)
    for (i,j),v in a.items():
        for l in range(tot-i+1):p[j+l]+=v*stir(tot-i,l)
    return p
@memo(None)
def h(parts,s):
    n=sum(parts)+s;r=n-1
    if r<=1:return (1,)
    out=[0]*((r-1)//2+1)
    for t in product(*(range(v+1) for v in parts)):
        ways=math.prod(C(v,u) for v,u in zip(parts,t))
        for m,c in enumerate(mixed(tuple(sorted(v-u for v,u in zip(parts,t) if v>u)),s)):
            if not c:continue
            u=m+sum(t)-1;d=r-u
            if not d:continue
            scale=c*ways*(-1)**(d+1)
            w=h(tuple(sorted(v for v in t if v>1)),m+t.count(1)) if u else (1,)
            for j,y in enumerate(fib(d if u else d-1)):
                for k,z in enumerate(w):out[j+k]+=scale*y*z
    return tuple(out)
def bad(a):
    if len(a)<3:return False
    if len(a)==3:return a[1]**2<4*a[0]*a[2]
    s=(math.log(a[0])-math.log(a[-1]))/(len(a)-1)
    lg=[math.log(c)+i*s for i,c in enumerate(a)]
    z=np.roots([math.exp(y-max(lg)) for y in reversed(lg)])
    if any(abs(x.imag)>1e-6*max(1e-50,abs(x)) for x in z):
        p=sp.Poly.from_list(list(reversed(a)),sp.Symbol('t')).sqf_part()
        return p.count_roots()<p.degree()
    return False
print("complete graph K5 gamma:",h((),5))
families=([((),k) for k in range(6,42)]
         +[((a,b),s) for a in range(2,7) for b in range(a,18) for s in range(0,4)]
         +[((a,b,c),s) for a in range(2,5) for b in range(a,7) for c in range(b,10) for s in range(0,3)])
for i,(p,s) in enumerate(families):
    a=h(p,s)
    if bad(a):
        print('FOUND',p,s,a,flush=True);break
else:print("No candidate among",len(families),"graphs.")
```

