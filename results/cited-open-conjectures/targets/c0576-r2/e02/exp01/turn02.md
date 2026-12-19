```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

def setup(nT):
    E=frozenset(range(1,8))
    lines=list(map(frozenset,combinations(sorted(E),2)))
    tri=sorted({frozenset((i,j,i^j)) for i,j in lines},key=sorted)
    planes=tri+[E-t for t in tri]
    T=tri[0] if nT==3 else E-tri[0]
    I=[k for k in lines if k<=T]; O=[k for k in lines if not k<=T]
    group=[dict(zip(sorted(E),p)) for p in permutations(sorted(E))
           if {p[i-1] for i in T}==T and all(frozenset(p[i-1] for i in t) in tri for t in tri)]
    maps=[[O.index(frozenset(g[i] for i in k)) for k in O] for g in group]
    vis=[{i:j for j,H in enumerate(planes) if k<=H for i,l in enumerate(I) if l<=H} for k in O]
    bad=lambda k,j: bool(O[k]&O[j]&T or any(O[j]|O[k]<=H and len(T&H)<2 for H in planes)
                           or any(vis[k][i]!=vis[j][i] for i in vis[k].keys()&vis[j].keys()))
    supports=[]
    def visit(s,rest,u):
        mask=sum(1<<j for j in s)
        if all(mask<=sum(1<<m[j] for j in s) for m in maps): supports.append(s)
        for t,k in enumerate(rest):
            v=u if O[k]&T else u&O[k]
            if v: visit(s+[k],[j for j in rest[t+1:] if not bad(k,j)],v)
    visit([],list(range(len(O))),E-T)
    return E,lines,planes,T,I,O,group,vis,supports

def centers(h,T,I):
    # [p,T] bounds for incident edges; [0,T] bounds for disjoint edges
    # and half-integral triangle matchings (all fractional matching vertices on <=4 points).
    rows=[]
    def rec(c,loads):
        j=len(c)
        if j==len(I):
            if all(sum(c[i] for i,l in enumerate(I) if l<=set(t))<=2*h for t in combinations(T,3)):
                rows.append(c)
            return
        k=I[j]
        cap=min([h-loads[p] for p in k]+[h-v for i,v in enumerate(c) if not I[i]&k])
        for v in range(cap+1):
            rec(c+[v],{p:u+v*(p in k) for p,u in loads.items()})
    rec([],{p:0 for p in T})
    return np.array(rows,dtype=np.int16)

for nT in (3,4):
    E,lines,planes,T,I,O,group,vis,supports=setup(nT)
    print("plane size",nT,"columns: h, central tuples, orbit-screened negative lower bounds by |S|")
    for h in range(1,11):
        C=centers(h,T,I); base=h*(h-1)//2-(C*(C-1)//2).sum(axis=1)
        totals=Counter()
        for S in supports:
            if S and h<2: continue
            stab=[g for g in group if {frozenset(g[i] for i in O[k]) for k in S}=={O[k] for k in S}]
            # Encode lex order injectively.
            key=(h+1)**np.arange(len(I),dtype=np.int64)
            code=C@key
            ok=np.ones(len(C),dtype=bool)
            for g in stab:
                perm=[I.index(frozenset(g[p] for p in l)) for l in I]
                if perm!=list(range(len(I))): ok &= code<=C@key[perm]
            m=np.array([sum(i in vis[k] for k in S) for i in range(len(I))])
            if any(m): ok &= (C[:,m>0]<=h-2).all(axis=1)
            lower=base-(C*(C<=h-2)).sum(axis=1)-len(S)*(h-1)+C@m
            totals[len(S)]+=int(np.sum(ok&(lower<0)))
        print(h,len(C),dict(sorted(totals.items())),flush=True)
```
