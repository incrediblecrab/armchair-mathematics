```python
from math import comb, log, exp
from functools import cache
import numpy as np, random
random.seed(7307)
@cache
def B(n,k,q):
    if k==0 or k==n:return 1
    return B(n-1,k-1,q)+q**k*B(n-1,k,q)
@cache
def Z(d):return tuple((-1)**i*comb(d-i,i) for i in range(1+d//2))
def calc(r,terms,h):
    if not r:return (1,)
    p=[0]*(1+(r-h)//2)
    for i,c,A in terms:
        d=r-i
        for j,z in enumerate(Z(d-h)):
            w=(-1)**(d+1)*c*z
            for k,b in enumerate(A):p[k+j]+=w*b
    return tuple(p)
# A family of projective spaces with a common rank-u subspace, in
# otherwise direct-sum position. Add n free points and truncate to rank r.
@cache
def g(u,blocks,n,q,r,h):
    from itertools import product
    def terms():
        for w in range(min(r-1,u)+1):
            for J in product(*(range(min(r-w,a+1)) for a in blocks)):
                j=sum(J)
                if j+w>=r:continue
                N=B(u,w,q)*q**((u-w)*j)
                for a,i in zip(blocks,J):N*=B(a,i,q)
                js=tuple(sorted(i for i in J if i))
                for k in range(min(n,r-1-w-j)+1):
                    yield w+j+k,N*comb(n,k),g(w,js,k,q,w+j+k,0)
    return calc(r,terms(),h)
def score(g):
    if len(g)<3:return 1.
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=sorted(np.roots([exp(log(c)-log(g[0])+i*s) for i,c in enumerate(g)][::-1]),key=lambda v:v.real)
    if max(abs(x.imag)/abs(x) for x in z)>1e-8:return -max(abs(x.imag)/abs(x) for x in z)
    return min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:]))
best=(2,)
for it in range(3400):
    r=random.randint(5,12);q=random.choice([2,4,16,256,2**20])
    u=random.randint(0,r);k=random.randint(0,3)
    blocks=tuple(sorted(random.choices(list(range(1,1+min(7,r))),k=k)))
    n=random.choice([0,5,r,q**random.randrange(1,r+1)*random.choice([1,3,7])])
    if u+sum(blocks)+n<r:continue
    G=g(u,blocks,n,q,r,1);s=score(G)
    if s<best[0]:best=s,(u,blocks,n,q,r)
    if s<0:print("candidate",it,best,G,flush=True);break
print("best modular join + free extension",best)
```

