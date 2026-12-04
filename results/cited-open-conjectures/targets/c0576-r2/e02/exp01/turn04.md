```python
from itertools import combinations, permutations, product
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

def cover_test(inc, rhs, budget):
    # Every rejection uses an integer fractional-packing cut; every acceptance
    # uses an explicitly checked rational point cover, not the LP status.
    inc=np.asarray(inc,dtype=np.int64)
    rhs=np.ascontiguousarray(rhs,dtype=np.int64)
    budget=np.asarray(budget,dtype=np.int64)
    keys,inv=np.unique(np.column_stack((budget,rhs)),axis=0,return_inverse=True)
    b,R=keys[:,0],keys[:,1:]
    keep=b>=0
    calls=cuts=0
    def integers(x):
        f=[Fraction(float(z)).limit_denominator(100000) for z in x]
        den=lcm(*(z.denominator for z in f))
        return den,np.array([int(z*den) for z in f],dtype=np.int64)
    for i in range(len(b)):
        if not keep[i]: continue
        sol=linprog(np.ones(inc.shape[1]),A_ub=-inc,b_ub=-R[i],bounds=(0,None),method='highs')
        assert sol.success
        calls+=1
        den,x=integers(sol.x)
        assert np.all(x>=0) and np.all(inc@x>=den*R[i])
        if sum(x)<=den*b[i]: continue
        den,y=integers(-sol.ineqlin.marginals)
        assert np.all(y>=0) and np.all(y@inc<=den) and R[i]@y>den*b[i]
        keep &= R@y<=den*b
        cuts+=1
    return keep[inv],(len(b),calls,cuts)

def experiment(nt):
    E=frozenset(range(1,8))
    P=list(map(frozenset,combinations(sorted(E),2)))
    tri=sorted({frozenset((i,j,i^j)) for i,j in P},key=sorted)
    H=tri+[E-t for t in tri]; T=tri[0] if nt==3 else E-tri[0]; ti=H.index(T)
    I=[k for k in P if k<=T]; O=[k for k in P if not k<=T]
    ii=[P.index(k) for k in I]; oo=[P.index(k) for k in O]
    G=[dict(zip(sorted(E),p)) for p in permutations(sorted(E))
       if {p[i-1] for i in T}==T and all(frozenset(p[i-1] for i in t) in tri for t in tri)]
    maps=[[O.index(frozenset(g[i] for i in k)) for k in O] for g in G]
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
    centers=[]
    def rec(c,loads):
        i=len(c)
        if i==len(I):
            m=max(max(loads.values()),max((x+y for (l,x),(k,y) in combinations(zip(I,c),2) if not l&k),default=0))
            for h in range(max(1,m),11): centers.append([h]+c)
            return
        k=I[i]
        cap=min([10-loads[p] for p in k]+[10-v for l,v in zip(I,c) if not l&k])
        for v in range(cap+1): rec(c+[v],{p:u+v*(p in k) for p,u in loads.items()})
    rec([],{p:0 for p in T})
    data=np.array(centers,np.int16); key=11**np.arange(len(I),dtype=np.int64)
    batches=[]; generated=0
    lids=[[j for j,A in enumerate(H) if k<=A] for k in P]
    assert all(len(js)==3 for js in lids)
    stars=[[[P.index(k) for k in P if p in k and k<=A] for p in A] for A in H]
    matches=[[(i,j) for i,j in combinations(range(21),2) if P[i]|P[j]<=A and not P[i]&P[j]] for A in H]
    def close(h,c,b,upperC,upperB,q):
        a=h+2
        while len(a):
            old=c.copy()
            for j in range(14):
                for ids in stars[j]: b[:,j]=np.maximum(b[:,j],c[:,ids].sum(axis=1))
                for u,v in matches[j]: b[:,j]=np.maximum(b[:,j],c[:,u]+c[:,v])
            for i,js in enumerate(lids):
                c[:,i]=np.maximum(c[:,i],(b[:,js].sum(axis=1)-a+1)//2)
            good=(c<=upperC).all(axis=1)&(b<=upperB).all(axis=1)
            if np.array_equal(old[good],c[good]):
                if good.any(): batches.append(np.column_stack((a[good],q[good],c[good],b[good])).astype(np.int16))
                break
            c,b,a,q,upperC,upperB=[x[good] for x in (c,b,a,q,upperC,upperB)]
    # Buffer closure calls to amortize the flat-incidence operations.
    pending=[]; npend=0
    def flush():
        nonlocal npend
        if pending: close(*(np.concatenate(x,axis=0) for x in zip(*pending)))
        pending.clear(); npend=0
    for S in supports:
        h=data[:,0]; C=data[:,1:]; ok=(h>=2) if S else np.ones(len(h),bool)
        code=C@key
        for g,m in zip(G,maps):
            if {m[k] for k in S}!=set(S): continue
            perm=[I.index(frozenset(g[p] for p in l)) for l in I]
            if perm!=list(range(len(I))): ok &= code<=C@key[perm]
        forced={i:j for k in S for i,j in vis[k].items()}
        mult=np.array([sum(i in vis[k] for k in S) for i in range(len(I))],np.int16)
        q=h*(h-1)//2-(C*(C-1)//2).sum(axis=1)-len(S)*(h-1)+C@mult
        if forced: ok &= (C[:,list(forced)]<=h[:,None]-2).all(axis=1)
        ok &= q-(C*(C<=h[:,None]-2)).sum(axis=1)<0
        C=C[ok]; h=h[ok]; q=q[ok]
        cover={j for j,A in enumerate(H) if any(O[k]<=A for k in S)}
        for orient in product(*[([forced[i]] if i in forced else [-1]+js) for i,js in enumerate(pencil)]):
            mark=[i for i,j in enumerate(orient) if j>=0]
            Q=q-C[:,mark].sum(axis=1)
            use=Q<0
            if mark: use &= (C[:,mark]<=h[:,None]-2).all(axis=1)
            if not use.any(): continue
            cc=C[use]; ht=h[use]; n=len(ht); generated+=n
            c=np.zeros((n,21),np.int16); c[:,ii]=cc
            c[:,[oo[k] for k in S]]=2
            uc=c.copy(); uc[:,[oo[k] for k in range(len(O)) if k not in S]]=1
            b=np.zeros((n,14),np.int16); ub=b.copy()
            for j in range(14):
                if j==ti: b[:,j]=ub[:,j]=ht
                elif j in ip:
                    i=ip[j]
                    b[:,j]=cc[:,i]+2*(orient[i]==j)
                    ub[:,j]=np.minimum(ht,b[:,j]+int(orient[i]==-1))
                else: b[:,j]=2*int(j in cover); ub[:,j]=np.minimum(ht,2)
            pending.append((ht,c,b,uc,ub,Q[use])); npend+=n
            if npend>=6000: flush()
    flush()
    print("T",nt,"negative orientations",generated,"after integer closure",sum(map(len,batches)),flush=True)
    if not batches: return
    D=np.unique(np.vstack(batches),axis=0)
    print("distinct least completions",len(D),flush=True)
    for p in [0]+sorted(E):
        if not len(D): break
        a=D[:,0]; c=D[:,2:23]; b=D[:,23:]
        if not p:
            inc=[[int(v in A) for v in sorted(E)] for A in P+H]
            rhs=np.column_stack((c,b)); budget=a
        else:
            atoms=sorted(E-{p}); js=[j for j,A in enumerate(H) if p in A]
            cc=c[:,[P.index(frozenset((p,v))) for v in atoms]]
            inc=np.array([[int(v in H[j]) for v in atoms] for j in js],np.int64)
            rhs=b[:,js]-cc@inc.T; budget=a-cc.sum(axis=1)
        ok,stats=cover_test(inc,rhs,budget)
        D=D[ok]
        print(" interval",p,"survivors",len(D),"unique/LP calls/cuts",stats,flush=True)
    if not len(D): return
    a,q=D[:,0].astype(np.int64),D[:,1]; c=D[:,2:23].astype(np.int64); b=D[:,23:].astype(np.int64)
    B=np.column_stack([b[:,js].sum(axis=1) for js in lids])
    V=a**3-(b**3).sum(axis=1)-(3*(a[:,None]-B)*c**2+4*c**3).sum(axis=1)
    choose2=lambda x:x*(x-1)//2
    choose3=lambda x:x*(x-1)*(x-2)//6
    qq=choose3(a-1)-choose3(b).sum(axis=1)+((1-a[:,None]+B)*choose2(c)-4*choose3(c+1)).sum(axis=1)
    assert np.array_equal(qq,q)
    print("exact (h,V,Q) multiplicities",sorted(Counter(zip((a-2).tolist(),V.tolist(),q.tolist())).items()),flush=True)
    for i in np.flatnonzero(V>0)[:3]: print("positive candidate",D[i].tolist(),int(V[i]),flush=True)
experiment(3)
experiment(4)
```
