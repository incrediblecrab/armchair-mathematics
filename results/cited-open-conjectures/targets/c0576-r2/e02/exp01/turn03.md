```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

def screen(nt):
    E=frozenset(range(1,8))
    P=list(map(frozenset,combinations(sorted(E),2)))
    tri=sorted({frozenset((i,j,i^j)) for i,j in P},key=sorted)
    H=tri+[E-t for t in tri]
    T=tri[0] if nt==3 else E-tri[0]
    I=[k for k in P if k<=T]; O=[k for k in P if not k<=T]
    group=[dict(zip(sorted(E),p)) for p in permutations(sorted(E))
           if {p[i-1] for i in T}==T and all(frozenset(p[i-1] for i in t) in tri for t in tri)]
    maps=[[O.index(frozenset(g[i] for i in k)) for k in O] for g in group]
    vis=[{i:j for j,A in enumerate(H) if k<=A for i,l in enumerate(I) if l<=A} for k in O]
    def bad(k,j):
        return bool(O[k]&O[j]&T or any(O[j]|O[k]<=A and len(T&A)<2 for A in H)
                    or any(vis[k][i]!=vis[j][i] for i in vis[k].keys()&vis[j].keys()))
    supports=[]
    def visit(s,rest,u):
        mask=sum(1<<j for j in s)
        if all(mask<=sum(1<<m[j] for j in s) for m in maps): supports.append(s)
        for t,k in enumerate(rest):
            v=u if O[k]&T else u&O[k]
            if v: visit(s+[k],[j for j in rest[t+1:] if not bad(k,j)],v)
    visit([],list(range(len(O))),E-T)
    pencil=[[j for j,A in enumerate(H) if l<=A and A!=T] for l in I]
    ip={j:i for i,js in enumerate(pencil) for j in js}
    local=[]
    for k in P:
        local.append((k,[j for j,A in enumerate(H) if k<=A]))
    centers=[]
    def rec(c,loads):
        i=len(c)
        if i==len(I):
            m=max(max(loads.values()),max((x+y for (l,x),(k,y) in combinations(zip(I,c),2) if not l&k),default=0),
                  max((sum(x for l,x in zip(I,c) if l<=set(t))+1)//2 for t in combinations(T,3)))
            for h in range(max(1,m),11): centers.append([h]+c)
            return
        k=I[i]
        cap=min([10-loads[p] for p in k]+[10-v for l,v in zip(I,c) if not l&k])
        for v in range(cap+1): rec(c+[v],{p:u+v*(p in k) for p,u in loads.items()})
    rec([],{p:0 for p in T})
    data=np.array(centers,dtype=np.int16)
    counts=Counter(); dist=Counter(); examples=[]
    for S in supports:
        stab=[g for g in group if {frozenset(g[i] for i in O[k]) for k in S}=={O[k] for k in S}]
        h=data[:,0]; C=data[:,1:]; ok=(h>=2) if S else np.ones(len(h),bool)
        key=11**np.arange(len(I),dtype=np.int64); code=C@key
        for g in stab:
            perm=[I.index(frozenset(g[p] for p in l)) for l in I]
            if perm!=list(range(len(I))): ok &= code<=C@key[perm]
        forced={i:j for k in S for i,j in vis[k].items()}
        mult=np.array([sum(i in vis[k] for k in S) for i in range(len(I))],dtype=np.int16)
        q=h*(h-1)//2-(C*(C-1)//2).sum(axis=1)-len(S)*(h-1)+C@mult
        if forced: ok &= (C[:,list(forced)]<=h[:,None]-2).all(axis=1)
        ok &= q-(C*(C<=h[:,None]-2)).sum(axis=1)<0
        C=C[ok]; h=h[ok]; q=q[ok]
        cover={j for j,A in enumerate(H) if any(O[k]<=A for k in S)}
        for orient in product(*[([forced[i]] if i in forced else [-1]+js) for i,js in enumerate(pencil)]):
            marked=[i for i,j in enumerate(orient) if j>=0]
            Q=q-C[:,marked].sum(axis=1)
            use=Q<0
            if marked: use &= (C[:,marked]<=h[:,None]-2).all(axis=1)
            if not use.any(): continue
            c=C[use]; ht=h[use]; a=ht+2; Q=Q[use]
            b=np.zeros((len(ht),14),np.int16)
            for j,A in enumerate(H):
                if A==T: b[:,j]=ht
                elif j in ip: b[:,j]=c[:,ip[j]]+2*(j==orient[ip[j]])
                elif j in cover: b[:,j]=2
            # b are LOWER bounds; the unknown 0/1 exterior pair heights use
            # UPPER bounds only on the right of a necessary pencil inequality.
            ok=np.ones(len(ht),bool)
            for k,js in local:
                ck=c[:,I.index(k)] if k in I else (2 if O.index(k) in S else 1)
                ok &= b[:,js].sum(axis=1)<=a+2*ck
                for j,u in combinations(js,2): ok &= b[:,j]+b[:,u]<=a+ck
            for j,u in combinations(range(14),2):
                if len(H[j]&H[u])<2: ok &= b[:,j]+b[:,u]<=a
            counts["negative orientations"]+=len(ok)
            counts["pencil survivors"]+=int(ok.sum())
            if not ok.any(): continue
            c=c[ok]; b=b[ok]; a=a[ok]; ht=ht[ok]; Q=Q[ok]
            ok=np.ones(len(ht),bool)
            # [p,E]: after reserving each incident pair's minimum mass,
            # sum the residual plane constraints with multiplicities 0 or 1.
            for p in E:
                ix=[j for j,A in enumerate(H) if p in A]
                atoms=sorted(E-{p})
                cc=np.array([c[:,I.index(k)] if k in I else
                             np.full(len(a),2*int(O.index(k) in S),np.int16)
                             for v in atoms for k in [frozenset((p,v))]]).T
                inc=np.array([[int(v in H[j]) for v in atoms] for j in ix],np.int16)
                rem=b[:,ix]-cc@inc.T
                budget=a-cc.sum(axis=1)
                flags=np.array(list(product(range(2),repeat=len(ix)))[1:],np.int16)
                deg=(flags@inc).max(axis=1)
                ok &= (rem@flags.T<=budget[:,None]*deg).all(axis=1)
                if not ok.any(): break
            counts["point survivors"]+=int(ok.sum())
            for hh,qq in zip(ht[ok],Q[ok]): dist[int(hh),int(qq)]+=1
            if ok.any() and len(examples)<3:
                u=np.flatnonzero(ok)[0]
                examples.append((int(ht[u]),c[u].tolist(),[sorted(O[k]) for k in S],orient,b[u].tolist(),int(Q[u])))
    print("T",sorted(T),"counts",dict(counts),"survivors by (h,Q)",sorted(dist.items()),"examples",examples,flush=True)
screen(3)
screen(4)
```
