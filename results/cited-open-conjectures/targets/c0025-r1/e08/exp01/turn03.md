```python
from pathlib import Path
from collections import Counter
from fractions import Fraction
from random import Random
import numpy as np

def experiment():
    rng = Random(20261202)
    mul = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], np.uint8)
    wt = 4**np.arange(6)
    V = ((np.arange(4096)[:,None]//wt)%4).astype(np.uint8)
    canon = np.minimum.reduce([mul[t,V].astype(int) @ wt for t in (1,2,3)])
    P = np.unique(canon[1:])
    lookup = np.searchsorted(P,canon)
    X = V[P]
    def perm(Y):
        return lookup[Y.astype(int) @ wt].astype(np.int16)
    A = []
    for t in (1,2):
        Y=X.copy(); Y[:,0]^=mul[t,X[:,1]]; Y[:,4]^=mul[t,X[:,3]]
        A.append(perm(Y))
        Y=X.copy(); Y[:,0]^=mul[mul[t,t],X[:,3]]
        Y[:,4]^=mul[t,X[:,2]]; Y[:,5]^=mul[t,X[:,1]]
        A.append(perm(Y))
    A.extend([perm(X[:,[1,2,0,4,5,3]]),perm(X[:,[3,4,5,0,1,2]])])
    A=np.array(A)
    def setorb(seed,gens,cap):
        rows=[np.sort(np.array(seed,dtype=np.int16))]
        pos={rows[0].tobytes():0}
        maps=[]
        for row in rows:
            m=[]
            for g in gens:
                v=np.sort(g[row]); k=v.tobytes()
                if k not in pos:
                    if len(rows)==cap: return
                    pos[k]=len(rows); rows.append(v)
                m.append(pos[k])
            maps.append(m)
        return np.array(rows),np.array(maps,np.int16).T.copy()
    L,B=setorb([lookup[k] for k in (1,256,257,513,769)],A,1365)
    def ev(gs,w):
        p=np.arange(gs.shape[1],dtype=np.int16)
        for i in w: p=gs[i][p]
        return p
    def orb(x,gs):
        todo=[x]; seen={x}
        for u in todo:
            for g in gs:
                v=int(g[u])
                if v not in seen: seen.add(v); todo.append(v)
        return todo
    def orbs(gs):
        left=set(range(len(gs[0]))); ans=[]
        while left:
            a=orb(min(left),gs); left.difference_update(a); ans.append(a)
        return ans
    def order_filter(p):
        for x in (0,1,9,83,151,341):
            y=int(p[x]); d=1
            while y!=x: y=int(p[y]); d+=1
            if d not in (1,2,3,4,5,6,7,8,10,12,15): return False
        return True
    pool=[]
    for _ in range(1250):
        w=tuple(rng.randrange(6) for _ in range(45))
        p=ev(A,w)
        if order_filter(p): pool.append((w,p,ev(B,w)))
    def search():
        for trial in range(60000):
            (w,p,b),(v,r,c)=rng.sample(pool,2)
            if not all(order_filter(s) for s in (p[r],p[p[r]],r[r[p]])): continue
            for kind,gs,sub in (("lines",B,[b,c]),("points",A,[p,r])):
                os=orbs(sub)
                if len(os)==1: continue
                for S in sorted(os,key=len):
                    if len(S)!=315: continue
                    a=setorb(S,gs,416)
                    if a is None or len(a[0])!=416: continue
                    T,C=a
                    if sorted(map(len,orbs([ev(C,w),ev(C,v)])))==[1,100,315]:
                        return trial,kind,gs,T,C,w,v
        raise RuntimeError("no verified J2 on either hexagon orbit")
    trial,kind,Z,T,C,w,v=search()
    print("trial, 1365 orbit admitting a J2-invariant 315-set:",trial,kind,flush=True)
    print("J2 words:",''.join(map(str,w)),''.join(map(str,v)),flush=True)
    for name,gs in (("points",A),("lines",B),("416",C)):
        print(name,sorted(map(len,orbs([ev(gs,w),ev(gs,v)]))),flush=True)
    # A vertex adjacent to the base has exactly 416-1-100 = 315
    # neighbors in the base's 1365-orbit. Its J2 stabilizes this set.
    gs=np.concatenate((np.zeros((6,1),np.int16),C+1,Z+417),axis=1)
    target=Path("suz1782_incidence_v3.npz")
    if not target.exists():
        np.savez_compressed(target,gs=gs,T=T,A=A,B=B,L=L,w=w,v=v,kind=kind)
    I=np.arange(1782,dtype=np.int16)
    def trans(gens,x):
        rows=[I]; ix={x:0}
        for p in rows:
            for g in gens:
                y=int(g[p[x]])
                if y not in ix: ix[y]=len(rows);rows.append(g[p])
        return np.array(rows),ix
    def sch(gens,x,rows,ix,k):
        inv=np.argsort(rows,axis=1).astype(np.int16)
        result=[]
        for _ in range(k):
            p=rows[rng.randrange(len(rows))]
            g=gens[rng.randrange(len(gens))]
            s=inv[ix[int(g[p[x]])]][g[p]]
            if np.any(s!=I): result.append(s)
        return result
    def chain(gens,order):
        if order==1: return []
        for attempt in range(16):
            if not gens: return None
            x=max((rng.randrange(1,len(I)) for _ in range(12)),
                  key=lambda a:len(orb(a,gens)))
            rows,ix=trans(gens,x); n=len(rows)
            if n==1: continue
            assert order%n==0
            if n==order: return [rows]
            child=chain(sch(gens,x,rows,ix,18),order//n)
            if child is not None: return [rows]+child
        return None
    def weighted(gens,n):
        ch=chain(gens,n)
        if ch is None: raise RuntimeError("incomplete stabilizer chain")
        print("certified chain",n,[len(a) for a in ch],flush=True)
        head,*tail=ch
        hist=Counter()
        def visit(i,p):
            if i==len(tail):
                # Full permutations are head[j] o p; compare head[j] to p^{-1}.
                fs=np.count_nonzero(head==np.argsort(p).astype(np.int16),axis=1)
                vals,mults=np.unique(fs,return_counts=True)
                hist.update({int(f):int(m) for f,m in zip(vals,mults)})
            else:
                for q in tail[i]: visit(i+1,p[q])
        visit(0,I)
        assert sum(hist.values())==n and hist[1782]==1
        print("F histogram",sorted(hist.items()),flush=True)
        return sum(Fraction(m,n*f) for f,m in hist.items())
    J=[ev(gs,w),ev(gs,v)]
    a=weighted(J,604800)
    rows,ix=trans(gs,417)
    assert len(rows)==1365
    par=sch(gs,417,rows,ix,50)
    b=weighted(par,184320)
    # delta = E_H[(F-1)/F]. Double-count the other fixed vertices,
    # whose two H-orbits have stabilizers J2 and the above parabolic.
    delta=a+b
    G=448345497600
    print("two contributions, delta, D, 325D-89G:",
          a,b,delta,G*delta,G*(325*delta-89),flush=True)
experiment()
```
