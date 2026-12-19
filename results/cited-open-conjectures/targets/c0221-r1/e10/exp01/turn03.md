```python
from functools import lru_cache
from math import gcd
from collections import Counter
import time

rho=(0,0,1,2,1)
gap=(519,549,581,582,609,610,631,636)

@lru_cache(None)
def mons(a,b,j=0):
    if j==5:
        return ((),) if (a,b)==(0,0) else ()
    return tuple(((x,y),)+t for x in range(a+1)
                 for y in range((rho[j]-x)%3,b+1,3)
                 for t in mons(a-x,b-y,j+1))

def key(z):
    d,B=z
    return (sum(B[-1]),B[-1],sum(d),d,B)

def col(B):
    if B[0]<=B[1]:
        return B,int(B[0]!=B[1])
    return (B[1],B[0])+B[2:],-1

def canon(d,B,e):
    B,s=col(B)
    if not s:
        return None,0
    A=(d,B)
    T,t=col(tuple((y,x) for x,y in B))
    F=(d[::-1],T)
    if A==F and e*t==-1:
        return None,0
    return (A,s) if key(A)<=key(F) else (F,s*e*t)

def build(e):
    raw={B:canon((0,0),B,e) for B in mons(8,8)}
    rows=sorted({a for a,s in raw.values() if s},key=key)
    idx={a:i for i,a in enumerate(rows)}
    slots=set()
    for k in (3,6,9,12):
        for x in range(max(k-8,0),min(k,8)+1):
            d=(x,k-x)
            for B in mons(8-x,8-k+x):
                a,s=canon(d,B,e)
                if s: slots.add(a)
    slots=sorted(slots,key=key)
    C,L=[],[]
    for d,B in slots:
        c,l={},{}
        for j,(x,y) in enumerate(B):
            a,s=raw[B[:j]+((x+d[0],y+d[1]),)+B[j+1:]]
            if s:
                i=idx[a]
                c[i]=c.get(i,0)+s
                l[i]=l.get(i,0)+s*(x+y)
        C.append({i:z for i,z in c.items() if z})
        L.append({i:z for i,z in l.items() if z})
    return rows,slots,C,L

def add(v,b,s):
    for i,x in b.items():
        z=v.get(i,0)+s*x
        if z: v[i]=z
        else: v.pop(i,None)

def prim(v):
    g=0
    for z in v.values():
        g=gcd(g,z)
        if g==1: return v
    return {i:z//g for i,z in v.items()} if g>1 else v

def cancel(v,b,i):
    a,h=v[i],b[i]
    g=gcd(a,h)
    if h//g!=1: v={j:(h//g)*z for j,z in v.items()}
    add(v,b,-(a//g))
    return prim(v)

def red(v,E,n):
    v=v.copy()
    while v:
        i=min(v)
        if i>=n or i not in E: break
        v=cancel(v,E[i],i)
    return v

def echelon(C,J,n,cut=False,cert=False,wanted=()):
    E,K={},{}
    for j in J:
        v={i:z for i,z in C[j].items() if not cut or i<n}
        if cert: v[n+j]=1
        v=red(v,E,n)
        if v and min(v)<n: E[min(v)]=v
        elif j in wanted:
            assert cert
            K[j]={i-n:z for i,z in v.items() if i>=n}
    return E,K

def mv(C,v):
    out={}
    for j,z in v.items(): add(out,C[j],z)
    return out

def lev(z): return (sum(z[1][-1])-1)//3

for e in (1,-1):
    rows,S,C,L=build(e)
    n=len(rows)
    n0=sum(lev(z)==0 for z in rows)
    J0=[j for j,z in enumerate(S) if lev(z)==0]
    Jh=[j for j,z in enumerate(S) if lev(z)>0]
    E0,K=echelon(C,J0,n0,True,True,gap)
    Eh,_=echelon(C,Jh,n,cert=True)
    E,_=echelon(C,range(len(S)),n)
    E3,_=echelon(C,[j for j,z in enumerate(S) if sum(z[0])==3],n)
    print("eps",e,"n",n,"n0",n0,"slots0",len(J0),"rank0",len(E0),
          "slotsHigher",len(Jh),"rankHigher",len(Eh),"rankFull",len(E),
          "coupling rank",len(E)-len(Eh)-len(E0),"order3Rank",len(E3),
          "gapIndices",sorted(K),flush=True)
    assert set(K)==set(gap)
    spillRanks=[]
    F={i:{j:z for j,z in v.items() if j<n} for i,v in Eh.items()}
    for j in gap:
        k=K[j]
        spill=mv(C,k)
        assert all(i>=n0 for i in spill)
        v=spill.copy()
        v.update({n+h:z for h,z in k.items()})
        w=red(v,Eh,n)
        if min(w)>=n:
            lift={i-n:z for i,z in w.items()}
            assert not mv(C,lift)
            l=mv(L,lift)
            ob=red(l,E,n)
            print("gap",j,"spill",len(spill),"higher residual 0; lifted support",
                  len(lift),"first-order raw",len(l),"obstruction zero",not ob,flush=True)
        else:
            print("gap",j,"spill",len(spill),"higher residual nonzero; first level",
                  lev(rows[min(w)]),flush=True)
        h=red(spill,F,n)
        if h: F[min(h)]=h
        spillRanks.append(len(F)-len(Eh))
    print("cumulative spill ranks modulo higher image",spillRanks,flush=True)
    order=Jh+[j for j in J0 if j not in gap]+list(gap)
    Eall,Kall=echelon(C,order,n,cert=True,wanted=range(len(S)))
    raw_nonzero=0
    first_obs=[]
    for j,k in Kall.items():
        l=mv(L,k)
        raw_nonzero+=bool(l)
        if red(l,E,n): first_obs.append(j)
    print("higher-first full basis: classical relations",len(Kall),
          "dependent gap columns",sorted(set(gap)&set(Kall)),
          "raw nonzero Lk",raw_nonzero,"nonzero modulo full C",first_obs,flush=True)
```
