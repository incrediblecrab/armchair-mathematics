```python
from functools import cache
from collections import Counter
from math import comb,factorial,prod
import numpy as np, sympy as sp, random, time
@cache
def gb(n,k,q):
    return 1 if k in (0,n) else gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
O=()
def pg(r,q):
    return O if not r else (("p",r,q if r>=2 else 1),)
def aff(r,q): return pg(r,1) if r<=1 else (("a",r,q),)
def dow(r,g): return pg(r,1) if r<=1 else (("d",r,g),)
def mul(*Ts): return tuple(sorted(sum(Ts,())))
def rk(T): return sum(t[1] for t in T)
def tr(T,r):
    if r>=rk(T): return T
    if r<=1: return pg(r,1)
    if len(T)==1 and T[0][0]=="t": T=T[0][2]
    return (("t",r,T),)
def cone(T,q):
    if not T or len(T)==1 and T[0][0]=="p" and (rk(T)==1 or T[0][2]==q):
        return pg(rk(T)+1,q)
    return (("c",rk(T)+1,(T,q)),)
@cache
def down(T):
    if not T: return {O:1}
    if len(T)>1:
        a,b=T[:1],T[1:]; l=Counter()
        for u,m in down(a).items():
            for v,n in down(b).items(): l[mul(u,v)]+=m*n
        return dict(l)
    c,r,arg=T[0]
    if c=="p": return {pg(i,arg):gb(r,i,arg) for i in range(r+1)}
    if c=="t": return {**{u:n for u,n in down(arg).items() if rk(u)<r},T:1}
    if c=="c":
        l=Counter({O:1}); base,q=arg
        for u,n in down(base).items():
            l[cone(u,q)]+=n
            if u: l[u]+=n*q**rk(u)
        return dict(l)
    if c=="a":
        return {O:1,**{aff(i,arg):arg**(r-i)*gb(r-1,i-1,arg) for i in range(1,r+1)}}
    if c=="d":
        from sympy.utilities.iterables import partitions
        l=Counter()
        for z in range(r+1):
            for part in partitions(r-z):
                k=sum(part.values())
                mult=factorial(r)*arg**(r-z-k)//(factorial(z)*prod(factorial(b)**h*factorial(h) for b,h in part.items()))
                l[mul(dow(z,arg),*(dow(b-1,1) for b,h in part.items() for _ in range(h)))]+=mult
        return dict(l)
@cache
def H(T):
    if not T: return (1,)
    m=Counter(down(T))
    for u in sorted((u for u in m if u!=T),key=rk,reverse=True):
        m[u]=-m[u]
        for v,n in down(u).items():
            if v!=u: m[v]+=m[u]*n
    r=rk(T); a=[abs(m[O])]+[0]*(r-1)
    for u,n in m.items():
        d=r-rk(u)
        if d<2: continue
        for i,b in enumerate(H(u)):
            for j in range(1,d): a[i+j]+=abs(n)*b
    assert a==a[::-1],(T,a)
    return tuple(a)
def gam(h):
    p=list(h); d=len(p)-1; g=[]
    for i in range(1+d//2):
        a=p[i]; g.append(a)
        for j in range(d-2*i+1): p[i+j]-=a*comb(d-2*i,j)
    return g
best={}; ct=0
def check(T):
    global ct
    if rk(T)<5: return
    g=gam(H(T)); ct+=1
    assert min(g)>0
    scale=(g[0]/g[-1])**(1/(len(g)-1))
    v=[b/g[0]*scale**i for i,b in enumerate(g)]
    roots=sorted(np.roots(v[::-1]),key=lambda z:z.real)
    if any(abs(z.imag)>1e-8 for z in roots):
        print('CHECK',T,H(T),g,roots,flush=True)
        x=sp.Symbol('x'); p=sp.Poly.from_list(g[::-1],x).sqf_part()
        if p.count_roots(-sp.oo,sp.oo)!=p.degree(): raise SystemExit
        return
    gap=min(np.log(abs(a/b)) for a,b in zip(roots,roots[1:]))
    if gap<best.get(rk(T),(100,))[0]: best[rk(T)]=(gap,T,g)
start=time.monotonic(); random.seed(41)
for r in range(5,13):
    for q in (1,2,7,101,10007):
        for T in (pg(r,q),aff(r,max(2,q)),dow(r,q),tr(pg(r+2,q),r)):
            check(T)
while time.monotonic()-start<225:
    r=random.randint(5,11)
    def block(k):
        q=random.choice([2,3,7,101,10007])
        t=random.choice([pg(k,q),aff(k,q),dow(k,random.choice([1,5,101])),pg(k,1),tr(pg(k+random.randint(1,6),q),k)])
        if k>=2 and random.random()<.30: t=cone(tr(pg(k+2,q),k-1),q)
        return t
    k=random.randint(1,r)
    T=tr(mul(block(k),block(random.randint(max(1,r-k),r))),r)
    check(T)
    if ct%400==0: H.cache_clear(); down.cache_clear()
print('tested',ct)
for r,(gap,T,g) in sorted(best.items()): print(r,round(gap,5),T)
```
