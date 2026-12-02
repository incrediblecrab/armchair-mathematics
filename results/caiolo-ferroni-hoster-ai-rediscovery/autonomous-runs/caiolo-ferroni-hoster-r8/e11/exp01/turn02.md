```python
from pathlib import Path
import sys
work=Path("/home/runner/work/_temp/w/chow_pair5_qn84bcqr")
sys.path.insert(0,str(work))
src=r'''
from quadrics import *
from fractions import Fraction
import sympy as sp

@cache
def pointdist(T,mask):
    return {a:v for a,v in down(T).items() if a[0]==1 and keep1(a,mask)}

def lowers(T,mask):
    f={}; h={}
    for U in sorted(down(T)):
        if not flat(U,mask): continue
        n=U[0]
        if n==0:
            f[U]=h[U]=(1,)
            continue
        g=[0]*(n+1); corr=[0]*(n+1)
        for K,v in down(U).items():
            if K not in f: continue
            d=n-K[0]; s=(-1)**d*v
            for i,c in enumerate(f[K]):
                t=s*c
                corr[i+d]+=t
                g[i]-=t
                if i+d+1<=n: g[i+d+1]+=t
        for i in range(1,n+1): g[i]+=g[i-1]
        f[U]=tuple(g)
        z=[a+b for a,b in zip(g,corr)]
        assert z[-1]==0 and z[:-1]==z[-2::-1]
        h[U]=tuple(z[:-1])
    return h

def singles(T,m):
    upper=chow(T,m); lower=lowers(T,m)
    assert upper[BOT]==lower[T]
    sizes=down(T)
    gaps={p:[0]*T[0] for p in pointdist(T,m)}
    for p,v in gaps.items():
        for i,c in enumerate(upper[p]): v[i]+=c; v[i+1]+=c
    agg={p:[0]*T[0] for p in gaps}
    for U,hu in upper.items():
        if U[0]<2: continue
        for K,mult in hyper(U).items():
            if K not in lower or pts(U,m)-pts(K,m)!=1: continue
            du,dk=pointdist(U,m),pointdist(K,m)
            p,= (p for p in du if du[p]!=dk.get(p,0))
            fac=sizes[U]*mult
            for i,c in enumerate(lower[K]):
                for j,b in enumerate(hu): agg[p][i+j+1]+=fac*c*b
    for p,v in gaps.items():
        assert all(c%sizes[p]==0 for c in agg[p])
        gaps[p]=tuple(a-b-c//sizes[p] for a,b,c in zip(lower[T],v,agg[p]))
    return lower[T],gaps

y=sp.Symbol("y")
def rat(a): return Fraction(int(a.p),int(a.q))
def isolate(c,upper=None,eps=24):
    P=sp.Poly.from_list(list(reversed(c)),gens=y,domain=sp.ZZ)
    args={} if upper is None else dict(sup=sp.Integer(upper))
    ans=P.intervals(eps=sp.Rational(1,10**eps),inf=sp.Integer(0),**args)
    assert all(mult==1 for iv,mult in ans)
    return [(rat(l),rat(u)) for (l,u),mult in ans]
def gamma(h):
    d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return g
def minratio(h,gam=False):
    a=gamma(h) if gam else h
    iv=isolate([(-1)**i*c for i,c in enumerate(a)],None if gam else 1)
    assert len(iv)==(6 if gam else 7)
    ratios=[(v[0]/u[1],v[1]/u[0]) for u,v in zip(iv,iv[1:])]
    i=min(range(len(ratios)),key=lambda i:ratios[i][0])
    assert all(j==i or ratios[i][1]<v[0] for j,v in enumerate(ratios))
    return i+1,ratios[i],iv
def compare(a,b):
    if a[1]<b[0]: return -1
    if b[1]<a[0]: return 1
    if a==b: return 0
    raise ArithmeticError("refine isolation")
'''
(work/"single.py").write_text(src)
from single import *
import pickle
cases={}; chosen=[]
for e,t in product((1,2),(0,1,2)):
    T=top(e,t)
    base=chow(T,1)[BOT]
    gh=minratio(base,True)[1]; hh=minratio(base)[1]
    for m in range(8):
        if m==1: continue
        hm=chow(T,m)[BOT]
        gm=minratio(hm,True)[1]; i,rm,iv=minratio(hm)
        if compare(gm,gh)>=0 and compare(rm,hh)>=0: continue
        h,post=singles(T,m)
        assert h==hm
        cases[e,t,m]=(h,post)
        narrowed=[]
        for p,a in post.items():
            j,ra,va=minratio(a)
            if compare(ra,rm)<0:
                narrowed.append((p,i,j))
                chosen.append((e,t,m,p,i,j))
        print("det,norm,mask; gamma/H selection; singles; narrowed (point, before/after pair index from 0 toward -1):",
              e,t,m,compare(gm,gh)<0,compare(rm,hh)<0,len(post),narrowed,flush=True)
with (work/"singles.pkl").open("wb") as f: pickle.dump((cases,chosen),f)
print("totals",len(cases),sum(len(v[1]) for v in cases.values()),len(chosen),flush=True)
```
