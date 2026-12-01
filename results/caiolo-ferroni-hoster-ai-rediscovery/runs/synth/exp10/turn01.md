```python
from pathlib import Path
from tempfile import mkdtemp
import os, importlib.util, shutil
work = Path(mkdtemp(prefix="f10-", dir="."))
print("workspace", work, "accelerators", {x: bool(importlib.util.find_spec(x)) for x in ("flint","gmpy2","mpmath","cffi")}, "compiler", shutil.which("g++"))
src = r'''
from itertools import product
from math import comb,prod
from functools import cache
from collections import defaultdict

@cache
def gauss(n,k):
    if k<0 or k>n: return 0
    if k==0 or k==n: return 1
    return gauss(n-1,k-1)+(gauss(n-1,k)<<k)

class Theta:
    def __init__(self,paths,partial):
        self.p=tuple(paths)
        self.partial=partial
        def rank(s):
            return sum(s)-max(0,sum(b==p for b,p in zip(s,self.p))-1)
        V=[s for s in product(*(range(p+1) for p in paths)) if not
           (any(b==p for b,p in zip(s,paths)) and any(b==p-1 for b,p in zip(s,paths)))]
        self.V=sorted(V,key=rank)
        self.r={s:rank(s) for s in V}
        self.sub={s:[(u,prod(comb(b,c) for b,c in zip(s,u))) for u in self.V
                     if any(u) and all(c<=b for b,c in zip(s,u))] for s in V}
        self.z=tuple(0 for p in paths)
    def chord(self,u):
        return self.partial and u[-1]==1
    def optional(self,u):
        return any(b==p for b,p in zip(u[:-1],self.p[:-1]))
    def states(self,k,d):
        for j in range(k+1):
            for a in range(max(0,j-k+d),min(j,d)+1):
                for s in self.V[1:]:
                    if not self.chord(s):
                        yield (s,j,a,False)
                    else:
                        if sum(s)>1 or j==a:
                            yield (s,j,a,True)
                        if self.optional(s) and k-j>d-a:
                            yield (s,j,a,False)
    def down(self,S):
        s,j,a,v=S
        yield None,1
        for t in range(j+1):
            for b in range(max(0,t-j+a),min(t,a)+1):
                sub=gauss(a,b)*gauss(j-a,t-b)<<((a-b)*(t-b))
                for u,n in self.sub[s]:
                    y=self.r[u]
                    total=1<<((j-t)*y)
                    vis=0
                    if v and self.chord(u):
                        vis=1<<((j-t)*(y-1)+a-b)
                        if sum(u)>1 or t==b:
                            U=(u,t,b,True)
                            if U!=S: yield U,n*sub*vis
                    if total>vis and (not self.chord(u) or self.optional(u)):
                        U=(u,t,b,False)
                        if U!=S: yield U,n*sub*(total-vis)
    def dual(self,k,d):
        F={None:[1]}
        for S in self.states(k,d):
            s,j,a,v=S
            r=j+self.r[s]
            diff=[0]*(r+2)
            tail=[0]*(r+1)
            for U,n in self.down(S):
                f=F[U]
                h=r+1-len(f)
                m=n if h%2 else -n
                for i,c in enumerate(f):
                    t=m*c
                    diff[i]+=t
                    diff[i+h+1]-=t
                    tail[i+h]-=t
            f=[]
            val=0
            for b in diff[:-1]:
                val+=b
                f.append(val)
            assert f==f[::-1] and min(f)>0
            F[S]=f
        H=[u+v for u,v in zip(f,tail)]
        assert H[-1]==0 and H[:-1]==H[-2::-1] and min(H[:-1])>0
        return H[:-1]

def gamma(H):
    n=len(H)-1
    g=[]
    for i in range(n//2+1):
        g.append(H[i]-sum(c*comb(n-2*j,i-j) for j,c in enumerate(g)))
    return g

def rootcheck(H):
    import sympy as sp
    x=sp.Symbol("x")
    g=gamma(H)
    p=sp.Poly.from_list(g[::-1],x)
    iv=p.intervals()
    return len(H)-1, len(g)-1, sum(1 for (l,r),m in iv if r<=0),sum(m for (l,r),m in iv if r<=0)
'''
(work/"core.py").write_text(src)
exec(src)
for k in (0,1,3,6):
    for d in dict.fromkeys((-1,0,max(0,k-1),k)):
        partial=0<=d<k or d==0
        p=(6,6) if d==-1 else (6,6,1)
        T=Theta(p,partial)
        H=T.dual(k,max(0,d) if partial else 0)
        print(k,d,rootcheck(H),"ends",H[0],H[1],flush=True)
```
