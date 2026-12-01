```python
# Full gain expansions of complete multipartite graphs, with and without joints.
# With joints, a flat is one zero block plus connected nonzero blocks with
# vertex potentials modulo a common group element. Each nonzero block has
# a graphic lower interval. Use multiplicities of vertex types to count them.
from functools import lru_cache as memo
from itertools import product
from math import comb, log, exp
from collections import Counter
import sympy as sp, numpy as np, random, time
C=memo(None)
R=[0];L=[()];I={():0}
def node(c):
    k=tuple(sorted((i,int(n)) for i,n in c.items() if n))
    if k not in I:
        I[k]=len(R);R.append(max(R[i] for i,v in k)+1);L.append(k)
    return I[k]
@C
def mult(a,b):
    if not a:return b
    if not b:return a
    if a>b:return mult(b,a)
    c=Counter()
    for i,n in L[a]+((a,1),):
        for j,m in L[b]+((b,1),):
            if (i,j)!=(a,b):c[mult(i,j)]+=n*m
    return node(c)
def subs(v):return product(*(range(k+1) for k in v))
def count(v,w):
    n=1
    for a,b in zip(v,w):n*=comb(a,b)
    return n
def minus(v,w):return tuple(a-b for a,b in zip(v,w))
def conn(v,loops):
    return sum(v)<=1 or sum(i>0 for i in v)>1 or any(a and b for a,b in zip(v,loops))
@C
def partitions(v,loops):
    if not any(v):return ((0,0,1),)
    k=next(i for i,x in enumerate(v) if x);t=list(v);t[k]-=1
    c=Counter()
    for u in subs(tuple(t)):
        w=list(u);w[k]+=1;w=tuple(w)
        if w==v or not conn(w,loops):continue
        n=count(t,u);a=graphic(w,loops)
        for j,b,m in partitions(minus(v,w),loops):
            c[j+1,mult(a,b)]+=n*m
    if conn(v,loops):c[1,graphic(v,loops)]=1
    return tuple((j,a,n) for (j,a),n in c.items())
@C
def graphic(v,loops):
    if sum(v)<=1 or not conn(v,loops):return 0
    k=next(i for i,x in enumerate(v) if x);t=list(v);t[k]-=1;c=Counter()
    for u in subs(tuple(t)):
        w=list(u);w[k]+=1;w=tuple(w)
        if w==v or not conn(w,loops):continue
        a=graphic(w,loops);n=count(t,u)
        for j,b,m in partitions(minus(v,w),loops):c[mult(a,b)]+=m*n
    return node(c)
@C
def gain(v,loops,q,joints):
    if not any(v):return 0
    if not joints and (not conn(v,loops) or sum(v)==1):return 0
    c=Counter()
    for z in subs(v):
        if z==v:continue
        # With no joints, the zero part must be spanned by some unbalanced
        # components; here an induced connected component with an edge suffices (q>=2).
        if not joints and any(z) and (not conn(z,loops) or sum(z)==1):continue
        w=minus(v,z);a=gain(z,loops,q,joints);n=count(v,z)
        for j,b,m in partitions(w,loops):
            c[mult(a,b)]+=n*m*q**(sum(w)-j)
    return node(c)
@C
def FH(a):
    if not a:return (1,),(1,)
    r=R[a];f=[0]*(r+2);h=[0]*(r+1)
    for i,n in L[a]:
        d=r-R[i];n*=(-1)**d
        for j,b in enumerate(FH(i)[0]):
            v=n*b;h[j+d]+=v;f[j]-=v;f[j+d+1]+=v
    for i in range(1,r+1):f[i]+=f[i-1]
    h=[x+y for x,y in zip(f,h)]
    assert h[-1]==0 and h[:-1]==h[-2::-1]
    return tuple(f[:-1]),tuple(h[:-1])
def check(h):
    d=len(h)-1;g=[]
    for i in range(1+d//2):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    m=len(g)-1;v=[log(c) for c in g];s=(v[0]-v[-1])/m;v=[c+i*s for i,c in enumerate(v)]
    z=sorted(abs(i) for i in np.roots([exp(c-max(v)) for c in reversed(v)]))
    for j,(a,b) in enumerate(zip(z,z[1:]),1):
        p,q=(-exp(s)*(a*b)**.5).as_integer_ratio();y=g[-1];w=q
        for c in g[-2::-1]:y=y*p+c*w;w*=q
        if (-1)**j*y<=0:
            t=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
            if any(f.count_roots(-sp.oo,0)<f.degree() for f,e in t.sqf_list()[1]):return -1,g
            break
    return min(b/a for a,b in zip(z,z[1:])),g
rng=random.Random(2431);best={};seen=set();start=time.monotonic()
for t in range(9000):
    r=rng.randint(5,14);n=rng.choice([1,2,2,3])
    cuts=[0]+sorted(rng.sample(range(1,r),n-1))+[r]
    v=tuple(b-a for a,b in zip(cuts,cuts[1:]));loops=tuple(rng.choice([0,1]) for _ in v)
    if not conn(v,loops):continue
    q=rng.choice([2,4,16,128,65536]);joints=rng.randrange(2)
    a=gain(v,loops,q,joints)
    k=rng.randint(max(5,r-3),r)
    if k<r:a=node({i:n for i,n in L[a] if R[i]<k})
    if a in seen:continue
    seen.add(a);h=FH(a)[1];z,g=check(h)
    if z<best.get(k,(1e99,))[0]:best[k]=z,(v,loops,q,joints,k)
    if z<0:
        print("FOUND",v,loops,q,joints,k,"H",h,"gamma",g,flush=True);break
    if time.monotonic()-start>165 or len(R)>200000:break
print("exactly tested",len(seen),"lattice descriptions;",round(time.monotonic()-start,1),"seconds")
print(sorted(best.items()))
```
