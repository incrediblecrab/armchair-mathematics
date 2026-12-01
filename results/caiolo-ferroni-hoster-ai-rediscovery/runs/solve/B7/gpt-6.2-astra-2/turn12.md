```python
# The sparse-paving computation suggests a proof for ALL paving matroids.
# For T contained in [r-2], flag inclusion-exclusion gives
# beta_M(T union {r-1}) = sum_hyperplanes H E(|H|,T) - E(n,T),
# since all ranks up to r-2 are Boolean subsets. By Theorem 4.9 the
# gamma-polynomial is therefore sum_H gamma(F*_{U(r-1,|H|)})
# minus gamma(F*_{U(r-1,n)}). In Proposition 6.10 the coefficient of
# p_{r-2,k} in this difference is nonnegative: fix a (k+1)-subset A.
# Hyperplanes containing A already account for the entire subtracted
# binomial coefficient, by partitioning the (r-1)-subsets containing A.
# Thus the interlacing argument of Corollary 6.11 applies.
#
# Next test non-paving matroids formed by nested direct sums and truncations:
# in particular Schubert matroids with dramatically unequal block sizes.
# For P = trunc_r(A + B), all strict lower flats are product flats of
# total rank < r. Memoize their restriction types and aggregate equal types.
import math, time, random
import numpy as np
from itertools import product
from functools import lru_cache as memo
from collections import Counter

def B(r):return ('B',r)
def U(r,n):
    if r<=1 or r==n:return B(r)
    return ('U',r,n)
def PG(r,q):
    return B(r) if r<=1 else ('P',r,q)
def join(a,b):
    if a[1]==0:return b
    if b[1]==0:return a
    if a[0]==b[0]=='B':return B(a[1]+b[1])
    return ('D',a[1]+b[1],*sorted((a,b)))
def cut(a,r):
    if a[1]==r:return a
    if r<=1:return B(r)
    if a[0]=='T':a=a[2]
    if a[0]=='B':return U(r,a[1])
    if a[0]=='U':return U(r,a[2])
    return ('T',r,a)
@memo(None)
def gaussian(n,k,q):
    if k==0 or k==n:return 1
    return gaussian(n-1,k-1,q)+q**k*gaussian(n-1,k,q)
@memo(None)
def subs(a,k): # only enumerate the requested rank, never all flats
    if k==0:return ((B(0),1),)
    name,r,*dat=a
    if k==r:return ((a,1),)
    if name in ('B','U'):return ((B(k),math.comb(r if name=='B' else dat[0],k)),)
    if name=='P':return ((PG(k,dat[0]),gaussian(r,k,dat[0])),)
    if name=='T':return subs(dat[0],k)
    b,c=dat;cnt=Counter()
    for i in range(max(0,k-c[1]),min(b[1],k)+1):
        for v,m in subs(b,i):
            for w,n in subs(c,k-i):cnt[join(v,w)]+=m*n
    return tuple(cnt.items())
@memo(None)
def fib(d):
    return [(-1)**i*math.comb(d-i,i) for i in range(d//2+1)]
@memo(None)
def poly(a,aug):
    r=a[1]
    if r<2:return (1,)*(1+(r//2))
    h=[0]*((r if aug else r-1)//2+1)
    for k in range(r):
        total=[0]*(k//2+1)
        for t,n in subs(a,k):
            for i,v in enumerate(poly(t,True)):total[i]+=n*v
        for j,y in enumerate(fib(r-k if aug else r-k-1)):
            y*=(-1)**(r-k+1)
            for i,v in enumerate(total):h[i+j]+=y*v
    return tuple(h)
def bad(h):
    if len(h)<3:return False
    if len(h)==3:return h[1]*h[1]<4*h[0]*h[2]
    s=(math.log(h[0])-math.log(h[-1]))/(len(h)-1)
    lg=[math.log(c)+i*s for i,c in enumerate(h)]
    roots=np.roots([math.exp(y-max(lg)) for y in reversed(lg)])
    if any(abs(x.imag)>1e-7*max(1e-50,abs(x)) for x in roots):
        import sympy as sp
        p=sp.Poly.from_list(list(reversed(h)),sp.Symbol('t')).sqf_part()
        return p.count_roots()<p.degree()
    return False
def atom(k):
    q=random.choice([2,5,17,257,65537])
    return random.choice([B(k),PG(k,q),U(k,k+q),U(k,k*q)])
assert poly(U(3,4),False)==(3,5) and poly(B(5),False)==(1,22,16)
def case():
    a=atom(random.randint(2,7))
    for j in range(random.randint(2,6)):
        b=atom(random.randint(2,9))
        r=random.randint(max(2,min(a[1],b[1])),min(a[1]+b[1]-1,15))
        a=cut(join(a,b),r)
    return a
random.seed(2891)
t0=time.monotonic();n=0;best=(1e9,None)
for it in range(5000):
    a=case()
    if a[1]<5:continue
    h=poly(a,False);n+=1
    if bad(h):
        print('FOUND:',a,h,flush=True);break
    for i in range(1,len(h)-1):
        v=h[i]**2/(h[i-1]*h[i+1])*i*(len(h)-1-i)/((i+1)*(len(h)-i))
        if v<best[0]:best=v,(a,i)
    if n%100==0:subs.cache_clear();poly.cache_clear()
    if time.monotonic()-t0>235:break
print("tested",n,"best normalized Newton ratio",best,flush=True)
```
