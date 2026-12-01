```python
from math import comb, log, exp
from functools import lru_cache
import random, time
import numpy as np
import sympy as sp

# Bicircular matroid of a multigraph, optionally truncated. Model an
# edge ij by e_i - t_edge e_j with algebraically independent parameters,
# and a loop at i by e_i. Multiplicities can be arbitrarily large.
def study(w,loops,ts):
    n=len(w); full=(1<<n)-1
    def subs(s):
        t=s
        while t:
            yield t
            t=(t-1)&s
    tree=[0]*(full+1);forest=[[1]]; feasible=[True]
    for s in range(1,full+1):
        m=s.bit_count();b=s&-s;v=b.bit_length()-1;rest=s-b
        if not rest:tree[s]=1
        else:
            c=rest&-rest
            tree[s]=sum(tree[t]*tree[s-t]*sum(w[v][i] for i in range(n) if t>>i&1)
                        for t in subs(rest) if t&c)
        h=[0]*m
        for t in subs(s):
            if t&b and tree[t]:
                j=t.bit_count()-1
                for i,z in enumerate(forest[s-t]):h[j+i]+=tree[t]*z
        forest.append(h)
        # Every component of the induced multigraph must contain a cycle
        # for the coordinate span on s to be generated.
        ok=True;rest=s
        while rest and ok:
            c=rest&-rest
            while True:
                u=c
                for i in range(n):
                    if c>>i&1:
                        for j in range(n):
                            if w[i][j] and rest>>j&1:u|=1<<j
                if u==c:break
                c=u
            edges=sum(w[i][j] for i in range(n) if c>>i&1 for j in range(i) if c>>j&1)
            ok=bool(loops&c) or edges>=c.bit_count()
            rest-=c
        feasible.append(ok)
    if not feasible[full]: return []
    @lru_cache(None)
    def poly(s,b,r):
        if not r:return (1,),(1,)
        acc=[0]*(r+2);end=[0]*(r+1)
        for t in [0,*subs(s)]:
            if not feasible[t] or t.bit_count()>=r:continue
            u=t.bit_count()
            N=[0]*(s.bit_count()-u+b+1)
            for i,z in enumerate(forest[s-t]):
                if z:
                    for j in range(b+1):N[i+j]+=z*comb(b,j)
            for m,z in enumerate(N[:r-u]):
                if not z:continue
                d=r-u-m;c=z*(-1)**(d-1)
                for k,v in enumerate(poly(t,m,u+m)[0]):
                    acc[k]+=c*v;acc[k+d+1]-=c*v;end[k+d]+=c*v
        for k in range(1,r+1):acc[k]+=acc[k-1]
        f=tuple(acc[:-1]);h=tuple(x-y for x,y in zip(f,end))
        assert not h[-1] and h[:-1]==h[-2::-1] and f==f[::-1]
        return f,h[:-1]
    result=[poly(full,0,r)[1] for r in ts]
    poly.cache_clear()
    return result

def score(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    k=len(g)-1
    if k==2:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    scale=(log(g[0])-log(g[-1]))/k
    u=sorted(-z.real*exp(scale) for z in np.roots([
        exp(log(v)-log(g[0])+i*scale) for i,v in reversed(list(enumerate(g)))]))
    if min(u)>0 and all((-1)**j*sum(c*(-m)**i*n**(k-i) for i,c in enumerate(g))>0
                    for j,(a,b) in enumerate(zip(u,u[1:]),1)
                    for m,n in [((a*b)**.5).as_integer_ratio()]):
        return min((b-a)/(a+b) for a,b in zip(u,u[1:]))
    if sum(m for _,m in sp.Poly.from_list(g[::-1],sp.Symbol('x')).intervals())<k:return -1
    return 0
rng=random.Random(729);best=(2,None);count=0;start=time.monotonic()
for it in range(30000):
    n=rng.choice([5,6,6,7,7,8])
    w=[[0]*n for _ in range(n)]
    weights=[0,0,0,1,1,2,7,100,10**5]
    for i in range(n):
        for j in range(i):w[i][j]=w[j][i]=rng.choice(weights)
    loops=rng.randrange(1<<n);ts=range(5,n+1)
    for r,h in zip(ts,study(w,loops,ts)):
        s=score(h);count+=1
        if s<best[0]:best=s,(w,loops,r)
        if s<0:print("FOUND:",best,h,flush=True);quit()
    if time.monotonic()-start>190:break
print("Certified real:",count,"closest:",best)
```
