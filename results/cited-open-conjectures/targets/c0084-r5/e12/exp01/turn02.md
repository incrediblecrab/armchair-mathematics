```python
from itertools import permutations, product, combinations
from collections import Counter
import numpy as np

def d8():
    n = 8
    ident = tuple(range(1,9))
    J = (0,2,4,6,7)
    def key(a): return a if a > 0 else 17+a
    def desc(p):
        return tuple(i for i in range(7) if key(p[i]) > key(p[i+1])) + (
            (7,) if key(p[6]) > key(-p[7]) else ())
    def right(p,i):
        a=list(p)
        if i==7: a[6],a[7]=-a[7],-a[6]
        else: a[i],a[i+1]=a[i+1],a[i]
        return tuple(a)
    def strip(p):
        out=[]
        while (ds:=desc(p)):
            i=ds[0]; out.append(i); p=right(p,i)
        assert p==ident
        return out
    def refl(p,t):
        i,j,s=t
        return tuple((1 if a>0 else -1)*s*(j+1 if abs(a)==i+1 else i+1)
                     if abs(a) in (i+1,j+1) else a for a in p)
    def image(p,j):
        a,b=(p[j],p[j+1]) if j<7 else (p[6],-p[7])
        r=[0]*8
        r[abs(a)-1] += 1 if a>0 else -1
        r[abs(b)-1] -= 1 if b>0 else -1
        return tuple(r)
    h=(3,3,2,2,1,1,0,0)
    signs=np.array(list(product((-1,1), repeat=6)),dtype=np.int32)
    rows=[]
    for p in sorted(set(permutations(h))):
        v=np.tile(p,(64,1)).astype(np.int32)
        v[:,np.nonzero(p)[0]] *= signs
        rows.append(v)
    V=np.concatenate(rows)
    powers=7**np.arange(8,dtype=np.int32)
    codes=(V+3)@powers
    lut=np.full(7**8,-1,np.int32)
    lut[codes]=np.arange(len(V))
    def orbit_index(v): return int(lut[(np.array(v)+3)@powers])
    def minimum(v):
        p=[]
        for k in (3,2,1):
            p+=sorted(((i+1)*(1 if c>0 else -1) for i,c in enumerate(v) if abs(c)==k),key=key)
        a,b=[i+1 for i,c in enumerate(v) if not c]
        return tuple(p+[a,-b if sum(c<0 for c in p)%2 else b])
    T=[(i,j,s) for i,j in combinations(range(8),2) for s in (1,-1)]
    roots=[]
    for i,j,s in T:
        r=[0]*8; r[i]=1; r[j]=-s; roots.append(tuple(r))
    rid={r:i for i,r in enumerate(roots)}
    M=np.stack([lut[codes+(s*V[:,j]-V[:,i])*powers[i]+(s*V[:,i]-V[:,j])*powers[j]]
                for i,j,s in T])
    assert M.min()>=0 and len(V)==161280
    SM=[T.index((i,i+1,1)) for i in range(7)]+[T.index((6,7,-1))]
    old={ident}; frontier=old.copy(); tops=[]
    for k in range(1,7):
        frontier={right(p,i) for p in frontier for i in range(8)}-old
        old|=frontier
        tops += sorted(p for p in frontier if desc(p)==(1,3,5))
    assert len(tops)==53
    totals=Counter(); drops=Counter(); diffhist=Counter()
    first={}; label_hist=Counter()
    for a in tops:
        w=tuple(-i for i in a); word=strip(w); L=len(word)
        I=np.zeros(len(V),dtype=bool)
        I[orbit_index(tuple(-c for c in h))]=1
        for g in word: I |= I[M[SM[g]]]
        deg=I[M].sum(axis=0,dtype=np.int16)
        assert deg[I].min()==L
        neutral=np.flatnonzero(I & (deg==L))
        totals['tops']+=1; totals['comparable']+=I.sum(); totals['neutral']+=len(neutral)
        products={}
        for ti,(i,j,s) in enumerate(T):
            z=M[ti,neutral]
            ok=(V[neutral,i]-s*V[neutral,j]<0) & I[z]
            for k in neutral[ok & (deg[z]>L)]:
                products.setdefault(int(k),[]).append(ti)
        totals['decisive']+=len(products)
        for k,pos in products.items():
            u=minimum(V[k]); x=tuple(-c for c in u)
            assert set(desc(u)).isdisjoint(J)
            elig=[]; failures=[]
            for ti,(i,j,s) in enumerate(T):
                yi=M[ti,k]
                if not I[yi] or V[k,i]-s*V[k,j]>=0: continue
                ru=refl(u,T[ti]); lost=set(desc(ru)).intersection(J)
                dy=int(deg[yi])
                if not lost: elig.append((T[ti],dy))
                if ti not in pos: continue
                if lost: totals['positive ineligible products']+=1
                else: totals['positive eligible products']+=1
                for jj in sorted(lost):
                    gamma=image(u,jj)
                    beta=tuple(l-g for l,g in zip(roots[ti],gamma))
                    bi=rid[beta]; zi=M[bi,k]
                    assert I[zi] and jj not in desc(refl(u,T[bi]))
                    ii,j2,ss=T[bi]; assert V[k,ii]-ss*V[k,j2]<0
                    dz=int(deg[zi]); diffhist[dz-dy]+=1
                    label_hist[(dy-L,dz-L)]+=1
                    if dz<dy:
                        failures.append((jj+1,T[ti],T[bi],dy,dz))
            if failures:
                drops['pairs with degree drop']+=1
                rec=(L,w,x,failures,elig)
                first.setdefault('degree drop',rec)
                if any(f[-1]==L for f in failures):
                    drops['pairs with positivity loss']+=1
                    first.setdefault('positivity loss',rec)
            if not any(d>L for _,d in elig):
                drops['assertion failures']+=1
                first.setdefault('assertion failure',(L,w,x,pos,elig))
    print("D8; a of length <=6, D_R(a)={2,4,6}:",dict(totals))
    print("all positive lost-j exchanges; defect pairs",sorted(label_hist.items()),
          "degree-change histogram",sorted(diffhist.items()))
    print("exceptions",dict(drops),first)
d8()
```
