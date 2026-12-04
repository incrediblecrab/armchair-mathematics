```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

def relation(t):
    m=3*t
    words=["".join("0" if i in z else "1" for i in range(2*t))
           for z in combinations(range(2*t),t)]
    ids={w:i for i,w in enumerate(words)}
    adj=[set() for _ in words]
    for hub in combinations(range(m),t):
        others=[i for i in range(m) if i not in hub]
        for left in combinations(others,t):
            if others[0] not in left: continue
            w=[1 if i in hub else 0 if i in left else 2 for i in range(m)]
            R=[1]*m
            for i in reversed(range(m)):
                l=1
                for j in range(i+1,m):
                    if abs(w[i]-w[j])!=2:
                        l,R[j]=max(l,1+R[j]),max(R[j],1+l)
                if l>2*t: break
            else:
                u="".join(str(c) for c in w if c!=2)
                v="".join(str(c-1) for c in w if c!=0)
                flip=str.maketrans("01","10")
                adj[ids[u]].add(ids[v])
                adj[ids[v.translate(flip)]].add(ids[u.translate(flip)])
    return words,adj

def analyze(t):
    w,adj=relation(t)
    m=len(w)
    u,v=zip(*((i,j) for i in range(m) for j in adj[i]))
    u,v=np.array(u),np.array(v)
    n,lab=connected_components(csr_matrix((np.ones(len(u)),(u,v)),shape=(m,m)),
                               directed=True,connection="strong")
    F=np.array([[0]+[i-r for r,i in enumerate(j for j,c in enumerate(s) if c=="0")]+[t]
                for s in w])
    sizes=Counter(lab)
    cyclic=set(lab[u[lab[u]==lab[v]]])
    fwd=lab[w.index("0"*t+"1"*t)]
    bwd=lab[w.index("1"*t+"0"*t)]
    assert set((fwd,bwd))==cyclic
    print("t",t,"SCC sizes for 0^t1^t,1^t0^t:",sizes[fwd],sizes[bwd],
          "incident transient states",
          len({int(i) for i in np.r_[u,v] if lab[i] not in cyclic}))
    def allowed_rank(c, mode):
        src,dst=u[(lab[u]==c)&(lab[v]==c)],v[(lab[u]==c)&(lab[v]==c)]
        if mode=="forward":
            # 1+F_u(r_u) <= r_v. Also compute the greatest feasible solution.
            lo=np.ones(m,dtype=int);hi=np.full(m,t,dtype=int)
            for _ in range(m*t):
                old=lo.copy();np.maximum.at(lo,dst,F[src,old[src]]+1)
                if np.array_equal(old,lo):break
            for _ in range(m*t):
                old=hi.copy()
                for a,b in zip(src,dst):
                    val=np.searchsorted(F[a,1:t+1],old[b],side="left")
                    hi[a]=min(hi[a],val)
                if np.array_equal(old,hi):break
        else:
            lo=np.ones(m,dtype=int);hi=np.full(m,t,dtype=int)
            for _ in range(m*t):
                old=hi.copy();np.minimum.at(hi,dst,F[src,old[src]])
                if np.array_equal(old,hi):break
            for _ in range(m*t):
                old=lo.copy()
                for a,b in zip(src,dst):
                    val=1+np.searchsorted(F[a,1:t+1],old[b],side="left")
                    lo[a]=max(lo[a],val)
                if np.array_equal(old,lo):break
        return lo,hi
    def feats(s):
        F0=[i-r for r,i in enumerate(j for j,c in enumerate(s) if c=="0")]
        diff=[sum(1 if c=="0" else -1 for c in s[:i]) for i in range(2*t+1)]
        return dict(pos=sum(max(x,0) for x in diff),neg=sum(-min(x,0) for x in diff),
                    lead=max(diff),lag=-min(diff),middle=diff[t],
                    diagonal=tuple(i+1 for i,g in enumerate(F0) if g<i+1),
                    maxat=tuple(i for i,x in enumerate(diff) if x==max(diff)),
                    minat=tuple(i for i,x in enumerate(diff) if x==min(diff)))
    for c,mode in ((fwd,"forward"),(bwd,"backward")):
        lo,hi=allowed_rank(c,mode)
        states=[i for i in range(m) if lab[i]==c]
        assert all(1<=lo[i]<=hi[i]<=t for i in states)
        print(mode,"common constant ranks",
              [r for r in range(1,t+1) if all((F[i,r]<r if mode=="forward" else F[i,r]>=r)
                                             for i in states)],
              "bounds frequencies",sorted(Counter((lo[i],hi[i]) for i in states).items()))
        fails=Counter()
        for i in states:
            f=feats(w[i])
            if mode=="forward":
                fails["lead<=lag"]+=int(f["lead"]<=f["lag"])
                fails["area<=0"]+=int(f["pos"]<=f["neg"])
                fails["middle<=0"]+=int(f["middle"]<=0)
            else:
                fails["lag<=lead"]+=int(f["lag"]<=f["lead"])
                fails["area>=0"]+=int(f["neg"]<=f["pos"])
                fails["middle>=0"]+=int(f["middle"]>=0)
        print(mode,"exceptions to naive shuffle signs",dict(fails))
        if t==4:
            print(mode,"individual ranks",[(w[i],int(lo[i]),int(hi[i])) for i in states])
    # Can every transition be oriented by a single scalar per type
    # (including when the same binary projection is paired with another)?
    # Test the weakest local obstruction: if both spokes put a hub's r-th
    # occurrence after the satellites' r-th occurrence, can it still avoid?
    # Also look for forbidden PAIRS of occurrence ranks across all r,s.
    domin=np.zeros((t,t),int)
    for i,j in zip(u,v):
        for r in range(1,t+1):
            for s in range(1,t+1):
                # For the incoming pair L,H, H_s after L_r; for the
                # outgoing H,R, H_s after R_r.
                if F[i,r]<s and F[j,s]>=r:
                    domin[r-1,s-1]+=1
    print("no possible hub-s-th after both r-th",[(r+1,s+1) for r,s in zip(*np.where(domin==0))])
    print("incident forward SCC sorted by (lead,lag) and endpoints",
          sorted(Counter((feats(w[i])["lead"],feats(w[i])["lag"],w[i][0]+w[i][-1])
                         for i in range(m) if lab[i]==fwd).items()) if t==4 else "omitted")

for t in range(2,6):
    analyze(t)
```
