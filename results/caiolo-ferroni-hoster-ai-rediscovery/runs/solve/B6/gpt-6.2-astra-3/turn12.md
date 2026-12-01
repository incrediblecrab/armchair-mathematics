```python
from math import comb, factorial, log, exp
from functools import lru_cache as memo
import numpy as np, time

# Complete bipartite graph K_{a,b} joined to a u-clique.
# z=0,q=1: ordinary graphic arrangement. z=1: include all coordinate
# hyperplanes and all q gains on each edge (roots of unity over C).
def run(q,z,nmax):
    @memo(None)
    def hit(n,k,h):
        return sum((-1)**j*comb(h,j)*(z+q*(k-j))**n for j in range(h+1))
    @memo(None)
    def blocks(a,b,u,k):
        v=sum(comb(k,i)*hit(u,i,i)*hit(a,k,k-i)*hit(b,k,k-i)
              for i in range(min(k,u)+1))
        d=factorial(k)*q**k
        assert v%d==0
        return v//d
    @memo(None)
    def H(a,b,u):
        if a>b:return H(b,a,u)
        if a==1:return H(0,b,u+1)
        if b==1:return H(0,a,u+1)
        n=a+b+u;r=n-1+z
        if not r:return (1,)
        out=[(-1)**(r+1)]*r+[0]
        # initialize difference array for constant all-ones vector
        out=[0]*(r+1);out[0]=(-1)**(r+1);out[r]=-out[0]
        for s in range(a+1):
            for t in range(b+1):
                for k in range(min(a-s,b-t)+u+1):
                    d=n-s-t-k
                    if not 0<d<r:continue
                    c=blocks(a-s,b-t,u,k)*comb(a,s)*comb(b,t)
                    if c:
                        g=H(s,t,k);c*=(-1)**(d+1)
                        for j,v in enumerate(g):
                            out[j]+=c*v;out[j+d+1]-=c*v
        for i in range(1,len(out)):out[i]+=out[i-1]
        return tuple(out[:-1])
    closest=(1e10,None);cnt=0
    for n in range(5,nmax+1):
        for a in range(n//2+1):
            for b in range(a,n-a+1):
                u=n-a-b
                if not z and not u and not a:continue
                h=H(a,b,u);d=len(h)-1;g=[]
                for i in range(d//2+1):
                    g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
                if len(g)<3:continue
                if min(g)<=0:
                    print('nonpositive gamma',a,b,u,q,z,g);return True
                sc=(log(g[0])-log(g[-1]))/(len(g)-1)
                logs=[log(v)+i*sc for i,v in enumerate(g)]
                roots=np.sort_complex(np.roots([exp(l-max(logs)) for l in logs[::-1]]))
                cnt+=1
                if max(abs(roots.imag)/(1e-40+abs(roots)))>1e-6:
                    print('candidate',a,b,u,q,z,h,g,flush=True);return True
                gap=min(abs(roots[1:]/roots[:-1]-1))
                if gap<closest[0]:closest=gap,(a,b,u)
    print(q,z,cnt,closest,flush=True)
for p in [(1,0,25),(1,1,25),(2,1,25),(16,1,25),(4096,1,25)]:
    if run(*p):break
```
