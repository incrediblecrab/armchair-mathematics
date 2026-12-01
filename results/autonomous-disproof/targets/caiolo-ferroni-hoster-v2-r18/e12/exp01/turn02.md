```python
from pathlib import Path
w=Path("/home/runner/work/_temp/w/cone_chow_6d14hrai")
import sys
sys.path.insert(0,str(w))
from engine import *
src=r'''
from engine import *
from itertools import product
from functools import lru_cache

@lru_cache(None)
def geometry(q):
    pts=[v for v in product(range(q),repeat=4)
         if any(v) and next(c for c in v if c)==1]
    lev=spanflats(pts,q)
    subs=sum(lev,[])
    rank={U:k for k,ls in enumerate(lev) for U in ls}
    A=sum(1<<i for i,v in enumerate(pts) if not any(v[2:]))
    B=sum(1<<i for i,v in enumerate(pts) if not any(v[:2]))
    # GL(2,q) x GL(2,q) orbits: two intersections and total dimension.
    typ={U:(rank[U],rank[U&A],rank[U&B]) for U in subs}
    rep={t:U for U,t in typ.items()}
    inside={W:[U for U in subs if U&W==U] for W in subs}
    return subs,rank,A,B,typ,rep,inside

def dualdown(q,a,b):
    subs,dim,A,B,typ,rep,inside=geometry(q)
    cap={U:U.bit_count()+(a-1)*(U&A).bit_count()+(b-1)*(U&B).bit_count() for U in subs}
    @lru_cache(None)
    def bases(V,W):
        k=dim[W]-dim[V]
        if k==0: return 1
        z=sum(bases(V,H)*(cap[W]-cap[H]) for H in inside[W]
              if dim[H]==dim[W]-1 and H&V==V)
        assert z%k==0
        return z//k
    # Inclusion-exclude specified coloops, then Mobius-invert to impose span.
    # For |C|=m and span(C)=U, each term contributes
    # c*y^(m+k)*(1+y)^(cap[L]-m) to cyclic supersets D of C.
    terms={}
    for t,U in rep.items():
        dest={}
        for W in subs:
            if U&W!=U: continue
            h=dest.setdefault(typ[W],Counter())
            for V in inside[W]:
                if U&V!=U: continue
                k=dim[W]-dim[V]
                z=(-1)**k*bases(V,W)
                for L in inside[V]:
                    if U&L==U:
                        d=dim[V]-dim[L]
                        h[cap[L],k]+=z*(-1)**d*q**(d*(d-1)//2)
        terms[t]={s:[(v,k,c) for (v,k),c in h.items() if c]
                  for s,h in dest.items()}
    @lru_cache(None)
    def ext(t,m):
        out={}
        for s,ls in terms[t].items():
            f=[0]*(cap[rep[s]]-m+1)
            for v,k,c in ls:
                for j in range(v-m+1): f[j+k]+=c*comb(v-m,j)
            for j,c in enumerate(f):
                assert c>=0
                if c: out[s,m+j]=c
        return out
    bot=(typ[0],0)
    mult=ext(*bot)
    n=cap[subs[-1]]; r=n-4
    states=sorted(mult,key=lambda v:r-v[1]+v[0][0])
    ranks=[r-m+t[0] for t,m in states]
    assert ranks.count(0)==ranks.count(r)==1 and states[-1]==bot
    ix={v:i for i,v in enumerate(states)}
    down=[]
    for i,(t,m) in enumerate(states):
        row={ix[u]:c for u,c in ext(t,m).items()}
        assert row.pop(i)==1 and all(ranks[j]<ranks[i] for j in row)
        down.append(row)
    return ranks,down,[mult[v] for v in states]

def layersdown(rk,down,mult):
    r=rk[-1]; J=[]
    for i,row in enumerate(down):
        k=rk[i]; a=[int(i==0)]+[0]*k; bucket={}
        for j,c in row.items():
            p=k-rk[j]
            addto(bucket.setdefault(p,[0]*(rk[j]+1)),J[j],c)
        for p,v in bucket.items(): addto(a,tmul(v,p),-1)
        J.append(a)
    up=[{} for _ in rk]
    for j,row in enumerate(down):
        for i,c in row.items(): up[i][j]=c
    A=[[0]*(r+1) for i in range(r+1)]
    H=[None]*len(rk)
    for i in reversed(range(len(rk))):
        k=rk[i]; s=r-k; bucket={}
        for j,c in up[i].items():
            p=rk[j]-k
            addto(bucket.setdefault(p,[0]*(s-p+1)),H[j],c)
        h=[0]*(s+1); h[s]=(-1)**s*mult[i]
        for p,v in bucket.items(): addto(h,tmul(v,p),-1)
        H[i]=h; b=h.copy()
        for p,v in bucket.items(): addto(b,v,(-1)**p)
        addto(A[k],mul(J[i],b))
    G=[gamma(a,r) for a in A]
    assert G[-1]==gamma(J[-1],r) and not any(G[-2])
    return G,gamma(H[0][:-1],r-1)
'''
(w/"duals.py").write_text(src)
from duals import *
from time import monotonic
from fractions import Fraction
import pickle
for q,a,b in [(2,1,1),(3,1,1),(2,2,3),(2,1,9),(3,1,3)]:
    start=monotonic()
    rk,down,m=dualdown(q,a,b)
    G,h=layersdown(rk,down,m)
    if (q,a,b)==(2,1,1):
        assert h==[511,653599,30992090,228005263,306327217,38786762]
    path=w/f"dual_{q}_{a}_{b}.pkl"
    path.write_bytes(pickle.dumps(G))
    print("q,a,b",q,a,b,"rank",rk[-1],"types",len(rk),"incidences",sum(map(len,down)),
          "sec",round(monotonic()-start,2),"J",sturm(G[-1]),
          "finite",[(q**k,sturm(atQ(G,q**k))) for k in (1,2,4)],flush=True)
    if q==2 and a==b==1: print("J and Q=2 gamma",G[-1],atQ(G,2))
```
