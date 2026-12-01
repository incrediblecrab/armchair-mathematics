```python
# Over F_Q take the union of a full projective b-space (vector dimension b)
# and the F_q-rational points in a vector a-space, with a c-dimensional
# coordinate overlap. In contrast to gluing along full flats on both sides,
# the shared rational projective geometry spans a much denser flat on one side.
from functools import lru_cache
from math import comb
from itertools import accumulate
import sympy as sp,numpy as np,random,time
C=lru_cache(None)
@C
def gb(n,k,q):
    if k<0 or k>n:return 0
    if not k or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
@C
def nsub(b,c,v,t,q,Q):
    # v-subspaces in F_Q^b containing exactly t rational dimensions of F_q^c.
    return gb(c,t,q)*sum((-1)**i*q**(i*(i-1)//2)*gb(c-t,i,q)*gb(b-t-i,v-t-i,Q)
                         for i in range(min(c,v)-t+1))
@C
def fh(a,b,c,q,Q,r):
    if not r:return (1,),(1,)
    dd=[0]*(r+2);corr=[0]*(r+1)
    for v in range(min(b,r-1)+1):
        for t in range(min(v,c)+1):
            nv=nsub(b,c,v,t,q,Q)
            if not nv:continue
            for d in range(min(a-c,r-1-v)+1):
                j=v+d;z=r-j
                n=nv*gb(a-c,d,q)*q**((c-t)*d)
                f=fh(t+d,v,t,q,Q,j)[0]
                s=(-1)**(z+1)*n
                for i,u in enumerate(f):
                    w=u*s;dd[i]+=w;dd[i+z+1]-=w;corr[i+z]-=w
    f=tuple(accumulate(dd[:-1]));h=tuple(x+y for x,y in zip(f,corr))
    assert h[-1]==0 and h[:-1]==h[-2::-1]
    return f,h[:-1]
def gamma(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):g.append(h[j]-sum(a*comb(d-2*i,j-i) for i,a in enumerate(g)))
    return g
def check(g):
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    d=len(g)-1;a=[v*g[0]**i*g[1]**(d-i) for i,v in enumerate(g)]
    roots=np.roots([b/max(a) for b in a[::-1]])
    if all(z.imag==0 and z.real<0 for z in roots):
        z=sorted(float(-v.real) for v in roots)
        for i,(l,r) in enumerate(zip(z,z[1:]),1):
            p,q=((l+r)/2).as_integer_ratio();v=a[-1];den=1
            for b in a[-2::-1]:den*=q;v=b*den-p*v
            if (-1)**i*v<=0:break
        else:return True
    poly=sp.Poly.from_list(g[::-1],sp.Symbol("x"))
    return all(t.count_roots(-sp.oo,0)==t.degree() for t,k in poly.sqf_list()[1])
rng=random.Random(63191871);start=time.monotonic();ct=0
for it in range(5000):
    rank=rng.randrange(5,21);b=rng.randrange(2,rank);c=rng.randrange(1,b+1);a=rank-b+c
    q=rng.choice((2,3,7,31));Q=q**rng.choice((2,3,4,8))
    for r in {rank,rng.randint(5,rank)}:
        h=fh(a,b,c,q,Q,r)[1];g=gamma(h);ct+=1
        if not check(g):
            print("EXACT FAILURE: a,b,c,q,Q,rank",a,b,c,q,Q,r,"H",h,"gamma",g);raise SystemExit
    if it%100==99:fh.cache_clear()
    if time.monotonic()-start>110:break
print("checked",ct,"two-field projective unions and truncations")
```
