```python
from pathlib import Path
src = r'''
from itertools import combinations as C, permutations, product
from collections import Counter
import numpy as np
E=list(C(range(4),2))
F=[[f for f in E if f[0]^f[1]==e[0]^e[1]] for e in E]
stars=[[i for i,e in enumerate(E) if p in e] for p in range(4)]
pairs=[[0,5],[1,4],[2,3]]
actions=[]
for pi in permutations(range(4)):
    for t in range(4):
        rows=[]
        for i,e in enumerate(E):
            j=E.index(tuple(sorted(pi[u] for u in e)))
            flip=F[j].index(tuple(sorted(pi[v]^t for v in F[i][0])))
            rows.append((j,flip))
        actions.append(rows)
def image(s,act):
    out=[None]*6
    for v,(j,f) in zip(s,act):
        out[j]=v[::-1] if f else v
    return tuple(out)
def signatures(full=False):
    K=[(0,0),(2,0),(0,2)]
    if full: K += [(1,0),(0,1),(1,1)]
    seen=set()
    for s in product(K,repeat=6):
        if s in seen: continue
        seen.update(image(s,act) for act in actions)
        yield s
def branches(full=False):
    for s in signatures(full):
        def k(i,q):
            return s[i][next(j for j,f in enumerate(F[i]) if q in f)]
        def cap(i,q):
            v=k(i,q)
            if full or v or 2 in s[i]: return v
            return 1
        T=[(p,q) for p in range(4) for q in range(4)
           if all(k(i,q)==2 for i in stars[p])]
        O=[f for f in E if all(k(i,f[0])==2 for i in pairs[E.index(f) if E.index(f)<3 else 5-E.index(f)])]
        for bits in product(range(2),repeat=len(T)):
            tr={z for z,b in zip(T,bits) if b}
            for outer in [None]+O:
                # The complementary plane is assigned its height g separately.
                for g in ([2] if outer else range(3)):
                    n=np.array([int(2 in v) for v in s])
                    lin=-n.copy()
                    for p,q in tr: lin[stars[p]]+=1
                    if outer:
                        lin[pairs[min(E.index(outer),5-E.index(outer))]]+=1
                    marks=len(tr)+int(outer is not None)
                    low=[0]*6
                    upper=[-max(v) for v in s]  # H is a tallest plane.
                    for i,e in enumerate(E):
                        for j,f in enumerate(F[i]):
                            # Point stars and disjoint pairs in the crossing plane.
                            left=[2*int((p,q) in tr) for p in e for q in f]
                            l0,l1,l2,l3=left
                            demand=max(l0+l3,l1+l2,l0+l2+2*(outer==f),l1+l3+2*(outer==f))
                            low[i]=max(low[i],demand-s[i][j]-(not full and 2 not in s[i]))
                    sc=[0]*4
                    for p in range(4):
                        for q in range(4):
                            b=min(2 if (p,q) in tr else 1,min(cap(i,q) for i in stars[p]))
                            sc[p]=min(sc[p],2+2*b-sum(k(i,q) for i in stars[p]))
                    mc=[0]*3
                    for j,(i,l) in enumerate(pairs):
                        for f in F[i]:
                            q=f[0]
                            b=min(2 if outer==f else 1,g,cap(i,q),cap(l,q))
                            mc[j]=min(mc[j],2+2*b-g-k(i,q)-k(l,q))
                            other=next(f2 for f2 in F[i] if f2!=f)
                            mc[j]=min(mc[j],2-k(i,q)-k(l,other[0]))
                    off=tuple([-z for z in low]+upper+sc+mc)
                    yield (off,tuple(lin),marks),(s,tuple(sorted(tr)),outer,g)
A=np.vstack([-np.eye(6,dtype=int),np.eye(6,dtype=int),
             [[int(i in group) for i in range(6)] for group in stars+pairs]])
slope=np.array([0]*6+[1]*13)
def bases():
    ix=np.array(list(C(range(len(A)),6)))
    mat=A[ix]
    det=np.rint(np.linalg.det(mat)).astype('int64')
    ix,mat,det=ix[det!=0],mat[det!=0],abs(det[det!=0])
    adj=np.rint(np.linalg.inv(mat)*det[:,None,None]).astype('int64')
    assert np.all(mat@adj==det[:,None,None]*np.eye(6,dtype=int))
    return ix,det,adj
def vertices(rhs,bs):
    ix,d,adj=bs
    y=(adj@rhs[ix,:,None])[:,:,0] if rhs.ndim==2 else (adj@rhs[ix][...,None])[:,:,0]
    ok=np.all(y@A.T<=d[:,None]*rhs,axis=1)
    return y[ok],d[ok]
'''
path=Path("ag_gap2_experiment.py")
path.write_text(src)
exec(src)
bs=bases()
# Only the residual twos affect P. Other residuals are relaxed to {0,1}
# unless their opposite residual is two, in which case they must be zero.
br=dict(branches(False))
print("relaxed distinct projected score problems:",len(br),"invertible bases:",len(bs[0]),flush=True)
for h in (2,3,6,12,25,60):
    cache={}
    neg=Counter(); worst=(0,1,None)
    for (off,l,m),w in br.items():
        if off not in cache: cache[off]=vertices(h*slope+off,bs)
        y,d=cache[off]
        # Numerator of 2*d^2*P at each rational vertex y/d.
        v=(h*(h-1)+2*m*(1-h))*d*d-np.sum(y*(y-d[:,None]),axis=1)+2*d*(y@l)
        if np.any(v<0):
            neg[m]+=1
            j=np.argmin(v/d**2)
            num,den=int(v[j]),int(2*d[j]**2)
            if num*worst[1]<worst[0]*den:
                worst=(num,den,(w,tuple(y[j]),d[j]))
    print("h",h,"negative rational relaxations by mark count",sorted(neg.items()),"worst",worst,flush=True)
```
