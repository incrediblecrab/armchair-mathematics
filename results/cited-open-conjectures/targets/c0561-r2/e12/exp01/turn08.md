```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# For a smallest missing four-set K, keep the simultaneous tag pattern
# R_S={t : fiber t shatters S}, not separate one-tag missing statuses.
# Every E shattered by R_S certifies S union E in the nine-point family.
# Condition on the tag of a densest fiber. Keep exact five-core rank and
# shattering profiles, and impose cross-fiber chain constraints.
def bits(X): return sum(1<<x for x in X)
def elems(v):
    while v:
        b=v&-v
        yield b.bit_length()-1
        v-=b
def sub(s):
    t=s
    while True:
        yield t
        if not t:return
        t=(t-1)&s
cells={s:[bits(x for x in range(32) if x&s==u) for u in sub(s)] for s in range(32)}
rank=[bits(x for x in range(32) if x.bit_count()==i) for i in range(6)]
adj=[bits(y for y in range(x+1,32) if x&y!=x) for x in range(32)]
profiles=set()
count=0
def gen(F,P):
    global count
    count+=1
    r=tuple((F&b).bit_count() for b in rank)
    h=[0]*5
    for s,cs in cells.items():
        if s.bit_count()<=4 and all(F&c for c in cs):h[s.bit_count()]+=1
    profiles.add((r,tuple(h)))
    while P:
        x=(P&-P).bit_length()-1
        P^=1<<x
        gen(F|(1<<x),P&adj[x])
gen(0,(1<<32)-1)
assert count==7581
rec=sorted(profiles)
print("five-core exact rank/shattering records",len(rec),flush=True)

# For each tag collection, compute the full mask of shattered tag probes.
tcells=[[bits(x for x in range(16) if x&s==u) for u in sub(s)] for s in range(16)]
SH=[bits(s for s,cs in enumerate(tcells) if all(R&c for c in cs)) for R in range(65536)]

def build(j,heavy):
    missing=(1<<j)-1
    tags=[t for t in range(16) if t!=missing]
    parts=[missing&heavy, missing&~heavy, heavy&~missing,15&~(heavy|missing)]
    def typ(t):return tuple((t&p).bit_count() for p in parts)
    classes={}
    for t in tags:classes.setdefault(typ(t),[]).append(t)
    C=list(classes.values())
    ci={t:i for i,ts in enumerate(C) for t in ts}
    masks=[bits(ts) for ts in C]
    # The objective counts EVERY four-probe. In each s group, all its
    # tag parts have size 4-s. Keep the cheapest pattern with identical
    # tag marginals: discarding dearer columns is exact for this relaxation.
    rm={}
    for R in range(65536):
        if R>>missing&1:continue
        key=tuple((R&m).bit_count() for m in masks)
        z=SH[R]
        cost=tuple(sum(1 for E in elems(z) if E.bit_count()==4-s) for s in range(5))
        if key not in rm:rm[key]=list(cost)
        else:
            old=rm[key]
            for s in range(5):old[s]=min(old[s],cost[s])
    print("root, heavy, tag classes, distinct R marginals",j,heavy,len(C),len(rm),flush=True)
    def solve(N):
        nv=0;eq=[];ub=[];obj={}
        def var():
            nonlocal nv
            v=nv;nv+=1
            return v
        ps=[]; rr=[]; sz={}; heavyrow=None
        for ts in C:
            p={i:var() for i,(r,h) in enumerate(rec)
               if ts[0]!=heavy or sum(r)>=(N+14)//15}
            ps.append(p)
            eq.append(({v:1 for v in p.values()},1))
            for i,v in p.items():sz[v]=len(ts)*sum(rec[i][0])
            rr.append([var() for z in range(6)])
            for z in range(6):
                d={v:-rec[i][0][z] for i,v in p.items() if rec[i][0][z]}
                d[rr[-1][z]]=comb(5,z);eq.append((d,0))
        eq.append((sz,N))
        for i,p in enumerate(ps):
            if i==ci[heavy]:continue
            d={v:sum(rec[t][0]) for t,v in p.items()}
            d.update({v:-sum(rec[t][0]) for t,v in ps[ci[heavy]].items()})
            ub.append((d,0))
        # Prefix potentials on the 4-tag x 5-chain product. A point on
        # any fixed core maximal chain is selected with probability rr.
        dist={}
        for t in range(16):
            for z in range(6):
                u=dist[t,z]=var()
                d={u:-1}
                if t!=missing:d[rr[ci[t]][z]]=1
                prev=[(t^(1<<b),z) for b in range(4) if t>>b&1]
                if z:prev.append((t,z-1))
                if not prev:ub.append((d,0))
                for w in prev:ub.append((dict(d)|{dist[w]:1},0))
        ub.append(({dist[15,5]:1},1))
        for s in range(5):
            H=comb(5,s)
            # If no five-core antichain shatters s, only the empty R
            # is possible. Otherwise sum the local counts over S.
            if not any(h[s] for _,h in rec):continue
            qs={k:var() for k in rm}
            eq.append(({v:1 for v in qs.values()},H))
            for i,ts in enumerate(C):
                d={v:k[i] for k,v in qs.items() if k[i]}
                d.update({v:-len(ts)*rec[p][1][s] for p,v in ps[i].items() if rec[p][1][s]})
                eq.append((d,0))
            for k,v in qs.items():obj[v]=rm[k][s]
        def mat(rows):
            I=[];J=[];V=[]
            for i,(d,b) in enumerate(rows):
                for v,a in d.items():
                    if a:I.append(i);J.append(v);V.append(a)
            return coo_matrix((np.array(V,dtype=np.int64),(I,J)),shape=(len(rows),nv)).tocsr(),np.array([b for d,b in rows],dtype=np.int64)
        A,b=mat(ub); H,g=mat(eq); c=np.zeros(nv,dtype=np.int64)
        for v,a in obj.items():c[v]=a
        # Mass of any R column <= max_s C(5,s)=10; all other
        # variables (probabilities and chain potentials) are <=1.
        res=linprog(c,A_ub=A,b_ub=b,A_eq=H,b_eq=g,bounds=(0,10),method="highs")
        if not res.success:return res.message
        scale=1000000
        y=np.minimum(0,np.rint(res.ineqlin.marginals*scale)).astype(np.int64)
        z=np.rint(res.eqlin.marginals*scale).astype(np.int64)
        red=c*scale-A.T@y-H.T@z
        lower=int(b@y+g@z+10*np.minimum(red,0).sum())
        return -((-lower)//scale)
    return solve

# Start with the unbalanced root. Complementation also covers a missing
# full trace. Report h4 alone: ignoring all anchors is conservative.
for weight in range(1,5):
    solve=build(0,(1<<weight)-1)
    print("densest tag size",weight,"(N, certified h4, sufficient h4+anchors)",
          [(n,solve(n),6*(n-84)) for n in (86,87,88,90,96,102,108)],flush=True)
```
