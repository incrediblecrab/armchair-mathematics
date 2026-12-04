```python
from itertools import combinations as cb, permutations
from collections import Counter
from math import comb, floor, ceil
from time import monotonic
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

E=255
def sub(x,y): return x&y==x
def lab(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
def mask(xs): return sum(1<<(i-1) for i in xs)
fano={mask((i,j,i^j)) for i,j in cb(range(1,8),2)}
rk=[s.bit_count()-3+(2 if (E^s) in fano else min(3,(E^s).bit_count())) for s in range(256)]
cl=[s|sum(1<<j for j in range(8) if not s>>j&1 and rk[s|1<<j]==rk[s]) for s in range(256)]
F=[s for s in range(256) if cl[s]==s]
L,R,H=([s for s in F if rk[s]==k] for k in (2,3,4))
grp=[]
for u,v,w in permutations(range(1,8),3):
    if w==u^v: continue
    p=[(u if i&1 else 0)^(v if i&2 else 0)^(w if i&4 else 0) for i in range(1,8)]+[8]
    grp.append([mask(p[j] for j in range(8) if s>>j&1) for s in range(256)])
left={t for t in cb(R,3) if all(rk[x|y]==5 for x,y in cb(t,2))}
reps=[]
while left:
    t=min(left); left-={tuple(sorted(g[x] for x in t)) for g in grp}
    anc=[]
    for A in F:
        X=tuple(A&x for x in t); G=tuple(cl[A|x] for x in t)
        if max(map(rk.__getitem__,X))<=2 and all(g&h==A for g,h in cb(G,2)):
            anc.append((A,X,G))
    if all(min(map(rk.__getitem__,X))==2 for A,X,G in anc): reps.append((t,*anc[0]))
ix={s:i for i,s in enumerate(F)}
low=[0]*len(F); high=[0 if rk[s]<=1 else 8 if s==E else 4 for s in F]
low[ix[E]]=8
integ=[0]*len(F); base=[]
def row(dic,lo=0,hi=0): return (dic,lo,hi)
for B in F:
    for A in F:
        if A==B or not sub(A,B): continue
        mid=[s for s in F if s not in (A,B) and sub(A,s) and sub(s,B)]
        k=rk[B]-rk[A]
        if k==1:
            base.append(row({ix[A]:-1,ix[B]:1},0,np.inf)); continue
        atoms=[s for s in mid if rk[s]==rk[A]+1]
        if k==2:
            base.append(row({ix[A]:len(atoms)-1,ix[B]:1,**{ix[s]:-1 for s in atoms}},0,np.inf)); continue
        aids={s:len(low)+i for i,s in enumerate(atoms)}
        low.extend([0]*len(atoms)); high.extend([8]*len(atoms)); integ.extend([0]*len(atoms))
        base.append(row({ix[A]:1,ix[B]:-1,**{j:1 for j in aids.values()}}))
        for s in mid:
            base.append(row({ix[A]:1,ix[s]:-1,**{j:1 for f,j in aids.items() if sub(f,s)}},0,np.inf))
pairs=[(x,y,x&y,cl[x|y]) for x,y in cb(F,2) if not sub(x,y) and not sub(y,x)]
def solve(t,A,X,G,tm):
    lo={s:0 for s in F}; hi={s:high[ix[s]] for s in F}
    for s,k in [(E,8),(A,2),*zip(t,[3]*3),*zip(X,[1]*3),*zip(G,[4]*3)]: lo[s]=hi[s]=k
    while True:
        before=sum(hi[s]-lo[s] for s in F)
        for x,y,i,j in pairs:
            lo[j]=max(lo[j],lo[x]+lo[y]-hi[i]); lo[i]=max(lo[i],lo[x]+lo[y]-hi[j])
            hi[x]=min(hi[x],hi[i]+hi[j]-lo[y]); hi[y]=min(hi[y],hi[i]+hi[j]-lo[x])
        for x in F:
            for y in F:
                if sub(x,y): hi[x]=min(hi[x],hi[y]); lo[y]=max(lo[y],lo[x])
        assert all(lo[s]<=hi[s] for s in F)
        if before==sum(hi[s]-lo[s] for s in F): break
    wide=[s for s in L if hi[s]>=2]
    assert len(wide)<=1
    Vlo=low.copy(); Vhi=high.copy(); typ=integ.copy(); rows=base.copy(); costs=[0]*len(low)
    def var(a,b,c=0,integer=False):
        j=len(Vlo); Vlo.append(a); Vhi.append(b); costs.append(c); typ.append(int(integer)); return j
    bit={}
    for s in F:
        j=ix[s]; Vlo[j]=lo[s]; Vhi[j]=hi[s]
        if rk[s] not in (2,3,4): continue
        dct={j:-1}
        for k in range(1,hi[s]+1):
            v=var(int(lo[s]>=k),1,integer=True); bit[s,k]=v; dct[v]=1
            if k>1: rows.append(row({bit[s,k-1]:1,v:-1},0,np.inf))
        rows.append(row(dct))
    def addprod(i,j):
        k=var(0,1,1)
        rows.append(row({k:1,i:-1,j:-1},-1,np.inf))
    for h in H:
        if (h,4) in bit: costs[bit[h,4]]-=1
    for r in R:
        if (r,3) not in bit: continue
        u=bit[r,3]; costs[u]-=4
        if (r,4) in bit: costs[bit[r,4]]-=9
        for h in H:
            if sub(r,h) and (h,4) in bit: addprod(u,bit[h,4])
    # Exact line correction: select the value of the incident height sum
    # conditional on the t-th layer being active. Binomial is polynomial
    # also at negative arguments.
    def cond_quad(flag,ids,shift,weight):
        a=sum(Vlo[j] for j in ids); b=sum(Vhi[j] for j in ids)
        sel={}; accum={}
        for k in range(a,b+1):
            u=shift-k
            j=var(0,1,weight*(u*(u-1)//2),True)
            sel[j]=1; accum[j]=k-a
        rows.append(row({**sel,flag:-1}))
        d={j:1 for j in ids}
        d.update({j:-k for j,k in accum.items() if k})
        rows.append(row(d,a,np.inf))
        d[flag]=b-a; rows.append(row(d,-np.inf,b))
    for l in wide:
        rr=[r for r in R if sub(l,r)]
        for t0 in range(2,hi[l]+1):
            flag=bit[l,t0]
            cond_quad(flag,[ix[r] for r in rr],7+(len(rr)-1)*t0,-(t0-1))
            for h in H:
                if not sub(l,h): continue
                ss=[r for r in rr if sub(r,h)]
                # Encode sum z[r] + (4-z[h]); no integral relaxations here.
                k=var(4-hi[h],4-lo[h])
                rows.append(row({k:1,ix[h]:1},4,4))
                cond_quad(flag,[k]+[ix[r] for r in ss],4+(len(ss)-1)*t0,t0-1)
    i,j,d=zip(*((i,j,v) for i,(ds,_,__) in enumerate(rows) for j,v in ds.items() if v))
    M=coo_matrix((d,(i,j)),shape=(len(rows),len(costs))).tocsc()
    ans=milp(costs,integrality=typ,bounds=Bounds(Vlo,Vhi),
             constraints=LinearConstraint(M,[r[1] for r in rows],[r[2] for r in rows]),
             options={"time_limit":tm,"mip_rel_gap":0})
    lb=getattr(ans,"mip_dual_bound",None); val=getattr(ans,"fun",None)
    return [(lab(s),hi[s]) for s in wide],sum(hi[s]>=3 for s in R),ans.status,(
       None if lb is None else round(35+lb,4)),(None if val is None else round(35+val,4))
start=monotonic()
for i,(t,A,X,G) in enumerate(reps):
    print(i,tuple(map(lab,t)),"possible tall line(s), #possibly tall planes, solver status, Q lower/upper:",
          solve(t,A,X,G,8),"elapsed",round(monotonic()-start,1),flush=True)
```
