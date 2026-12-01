```python
from functools import cache
from itertools import product,combinations_with_replacement
from math import comb,prod,log,exp,gcd
from collections import Counter
import sympy as sp, numpy as np, random,time
# Clonal classes: M is the flag matroid obtained by successive free products
# of uniform blocks, with optional laminar child capacity and dualization.
# Use small ground sets via orbit subsets; complements give all dual flats.
def allpol(ns,rankfun):
    D=list(product(*(range(n+1) for n in ns)))
    rr={s:rankfun(s) for s in D}
    R=rr[ns]; z=(0,)*len(ns)
    def sub(s,i,delta): return s[:i]+(s[i]+delta,)+s[i+1:]
    def solve(dual):
        def rk(s):
            return sum(s)-R+rr[tuple(n-x for n,x in zip(ns,s))] if dual else rr[s]
        flats=[(s,rk(s)) for s in D if all(s[i]==n or rk(sub(s,i,1))>rk(s) for i,n in enumerate(ns))]
        flats.sort(key=lambda t:t[1])
        fs=[];h=[]
        for s,k in flats:
            a=[0]*(k+1); b=[0]*(k+1)
            if not k: a[0]=1
            else:
                for t,j,f in fs:
                    if j>=k or any(u>v for u,v in zip(t,s)): continue
                    d=k-j
                    m=(-1)**(1+d)*prod(comb(v,u) for u,v in zip(t,s))
                    for i,y in enumerate(f):
                        val=m*y;b[i+d]-=val
                        for l in range(d+1): a[i+l]+=val
            fs.append((s,k,a))
            if s==ns: h=[u+v for u,v in zip(a,b)]
        assert h[-1]==0 and h[:-1]==h[-2::-1] if rk(ns)>0 else h==[1]
        return h[:-1]
    return [solve(False),solve(True)]
def gam(h):
    p=list(h); d=len(p)-1; g=[]
    for i in range(1+d//2):
        a=p[i];g.append(a)
        for j in range(d-2*i+1):p[i+j]-=a*comb(d-2*i,j)
    return g
def build(ns):
    # rank evaluators from sums, truncations, elongations of laminar direct-sum nodes
    ops=[]; stack=[]
    for i,n in enumerate(ns):
        k=random.randint(1,n)
        stack.append((n,k,('u',i,k)))
        while len(stack)>1 and (i+1==len(ns) or random.random()<.45):
            m,k,t=stack.pop();p,l,s=stack.pop()
            v=random.choice([0,0,1,-1,random.randint(1-k-l,m+p-k-l)])
            v=max(1-k-l,min(m+p-k-l,v))
            stack.append((m+p,k+l+v,('a',s,t,k+l+v,v)))
    return stack[0][2]
def ev(t,S):
    if t[0]=='u': return min(S[t[1]],t[2]),S[t[1]]
    _,a,b,k,v=t
    u,n=ev(a,S);w,m=ev(b,S)
    return min(k,u+w+max(0,v),n+m),n+m
start=time.monotonic(); random.seed(641);tested=0; best=(100,None)
x=sp.Symbol("x")
while time.monotonic()-start<225:
    ns=tuple(random.randrange(2,12) for _ in range(random.randint(2,4)))
    if prod(n+1 for n in ns)>1200: continue
    t=build(ns)
    for dual,h in enumerate(allpol(ns,lambda s:ev(t,s)[0])):
        g=gam(h)
        if len(g)<3:continue
        lg=np.log([float(a) for a in g])
        z=np.roots(np.exp(lg-lg[0]+(lg[0]-lg[-1])*np.arange(len(g))/(len(g)-1))[::-1])
        tested+=1
        if any(abs(u.imag/u)>1e-6 for u in z):
            P=sp.Poly.from_list(g[::-1],x).sqf_part()
            if P.count_roots(-sp.oo,0)<P.degree():
                print('FOUND',ns,t,dual,h,g);raise SystemExit
        zz=sorted(map(abs,z)); m=min(v/u-1 for u,v in zip(zz,zz[1:]))
        if m<best[0]: best=(m,(ns,t,dual,g))
print(tested,best)
```
