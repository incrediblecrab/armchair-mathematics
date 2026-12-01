```python
# Search series extensions of uniform matroids, including very large ground
# sets at fixed rank. Represent the dual as a rank-k uniform matroid whose
# elements have been replaced by parallel classes. Its cyclic subsets index
# the upper intervals of the matroid being tested. A subset is cyclic iff
# it meets >k classes or every nonempty class has size >=2.
import math, random, numpy as np
from functools import lru_cache
from collections import Counter
from itertools import product

@lru_cache(None)
def fib(d):
    return tuple((-1)**i*math.comb(d-i,i) for i in range(d//2+1))

@lru_cache(None)
def smallchoices(p):
    z=Counter()
    for v in product(*(range(n+1) for n in p)):
        a=v.count(1); u=tuple(sorted(x for x in v if x>=2))
        z[a,u]+=math.prod(math.comb(n,y) for n,y in zip(p,v))
    return z

@lru_cache(None)
def gamma(b,s,p):
    # b = rank of the uniform matroid before series extensions,
    # s singleton classes, p the sizes of all nonsingleton classes.
    r=b+sum(i-1 for i in p)
    if r<=2:return (1,)
    m=s+len(p); k=m-b
    h=[(-1)**(r+1)*v for v in fib(r-1)]  # empty cyclic subset
    for (a,u),mult in smallchoices(p).items():
        # If at most k classes survive, no singleton can survive.
        if a==0 and 0<len(u)<=k:
            t=sum(x-1 for x in u);d=r-t
            if d:
                w=gamma(0,0,u)
                for i,x in enumerate(w):
                    for j,y in enumerate(fib(d)):h[i+j]+=(-1)**(d+1)*mult*x*y
        for l in range(max(0,k+1-len(u)-a),s+1):
            c=l+a+len(u)-k
            t=c+sum(x-1 for x in u);d=r-t
            if not d:continue
            w=gamma(c,a+l,u)
            n=(-1)**(d+1)*mult*math.comb(s,l)
            for i,x in enumerate(w):
                for j,y in enumerate(fib(d)):h[i+j]+=n*x*y
    return tuple(h)

def bad(h):
    if len(h)<3:return False
    if len(h)==3:return h[1]*h[1]<4*h[0]*h[2]
    s=(math.log(h[0])-math.log(h[-1]))/(len(h)-1)
    lg=[math.log(c)+i*s for i,c in enumerate(h)]
    z=np.roots([math.exp(y-max(lg)) for y in reversed(lg)])
    if any(abs(x.imag)>1e-6*max(1e-50,abs(x)) for x in z):
        import sympy as sp
        p=sp.Poly.from_list(list(reversed(h)),sp.Symbol('t')).sqf_part()
        return p.count_roots()<p.degree()
    return False

print("U(3,4), Boolean rank 5:",gamma(3,4,()),gamma(5,5,()),flush=True)
random.seed(719)
for it in range(1200):
    m=random.randrange(1,5)
    p=tuple(sorted(random.randrange(2,7 if m<3 else 5) for _ in range(m)))
    b=random.randrange(1,13)
    s=random.choice([max(0,b+1-m),b+1,b+5,25,100,10**3,10**6])
    h=gamma(b,s,p)
    if bad(h):
        print('FOUND: base rank, singleton count, series class sizes, gamma',b,s,p,h,flush=True)
        break
    if it%100==99:
        print('tested',it+1,flush=True)
        gamma.cache_clear()
```
