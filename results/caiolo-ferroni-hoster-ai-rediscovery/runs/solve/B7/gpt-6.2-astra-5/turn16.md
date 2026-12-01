```python
# A q-analogue of a paving matroid. Start with rank-r truncation of PG(n-1,q).
# Take k-spaces with pairwise intersection dimension <=r-2 and declare each
# a hyperplane: an independent r-set must not lie in any selected space.
# Exchange at size r-1 works because its span lies in at most one selected
# space. Lifted rank-metric codes supply explicitly constructible packings;
# taking a subcode of any desired cardinality is allowed.
from functools import lru_cache
from math import comb
from itertools import accumulate
import random,time,numpy as np,sympy as sp
C=lru_cache(None)
@C
def gb(n,k,q):
    if k<0 or k>n:return 0
    if not k or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

@C
def fh(r,n,q):
    if not r:return (1,),(1,)
    dif=[0]*(r+2);rem=[0]*(r+1)
    for j in range(r):
        z=r-j
        w=(-1)**(z+1)*gb(n,j,q)
        for i,a in enumerate(fh(j,j,q)[0]):
            v=w*a;dif[i]+=v;dif[i+z+1]-=v;rem[i+z]-=v
    f=tuple(accumulate(dif[:-1]))
    return f,tuple(x+y for x,y in zip(f,rem))[:-1]
def gamma(h):
    d=len(h)-1;g=[]
    assert h==h[::-1]
    for j in range(d//2+1):
        g.append(h[j]-sum(a*comb(d-2*i,j-i) for i,a in enumerate(g)))
    return tuple(g)
@C
def base(r,n,q):return gamma(fh(r,n,q)[1])
@C
def delta(r,k,q):
    a=fh(r-1,k,q)[0];b=fh(r-1,r-1,q)[0];v=gb(k,r-1,q)
    return gamma(tuple(x-v*y for x,y in zip(a,b)))

def check(g):
    assert min(g)>0
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    d=len(g)-1
    a=[v*g[0]**i*g[1]**(d-i) for i,v in enumerate(g)]
    roots=np.roots([b/max(a) for b in a[::-1]])
    if all(z.imag==0 and z.real<0 for z in roots):
        z=sorted(float(-v.real) for v in roots)
        for i,(l,r) in enumerate(zip(z,z[1:]),1):
            p,q=((l+r)/2).as_integer_ratio();v=a[-1];den=1
            for b in a[-2::-1]:den*=q;v=b*den-p*v
            if (-1)**i*v<=0:break
        else:return True
    p=sp.Poly.from_list(g[::-1],sp.Symbol("x"))
    return all(t.count_roots(-sp.oo,0)==t.degree() for t,k in p.sqf_list()[1])

rng=random.Random(9261735);start=time.monotonic();ct=0
for it in range(12000):
    r=rng.randint(5,25);k=r+rng.randrange(0,8);n=k+rng.randrange(1,k+10)
    q=rng.choice([2,3,7,31,257])
    d=k-r+2
    m=q**(max(k,n-k)*max(0,min(k,n-k)-d+1))
    # Besides the code, if n>=2k one can put a further k-space at infinity.
    if n>=2*k:m+=1
    v=base(r,n,q);w=delta(r,k,q)
    for s in {1,m,rng.randrange(1,m+1)}:
        g=tuple(x+s*y for x,y in zip(v,w));ct+=1
        if not check(g):
            H=[sum(g[i]*comb(r-1-2*i,j-i) for i in range(min(j,r-1-j,len(g)-1)+1))
               for j in range(r)]
            print("EXACT FAILURE: r,n,q,k,number of selected spaces",r,n,q,k,s,"H",H,"gamma",g)
            raise SystemExit
    if time.monotonic()-start>110:break
print("Exactly checked",ct,"q-paving modifications, including near-packing-size examples")
```
