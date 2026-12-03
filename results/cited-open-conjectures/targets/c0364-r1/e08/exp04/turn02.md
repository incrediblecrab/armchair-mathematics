```python
from pathlib import Path
import sys
work = Path("/tmp/lr8_prefix_dui5lxzi")
sys.path.insert(0, str(work))
import prefix as p

src = r'''
import numpy as np
from time import monotonic
import prefix as p

def maximal_low(s,t):
    # A saturated coordinate represents its entire unbounded upper interval.
    P=p.load(f"p{s}_{t}.pkl")
    R=np.array(list(P),dtype=np.int16)
    W=np.array(list(P.values()),dtype=np.uint16)
    assert sum(map(int,W))<65536
    cap=R.max(axis=0)
    dims=tuple(int(z)+1 for z in cap)
    hist=np.zeros(4,dtype=np.int64)
    tops=[]
    upper_x={}
    for x in reversed(range(dims[0])):
        upper_y=None
        for y in reversed(range(dims[1])):
            h=np.zeros(dims[2:],dtype=np.uint16)
            sel=(R[:,0]<=x)&(R[:,1]<=y)
            np.add.at(h,tuple(R[sel,2:].T),W[sel])
            for j in range(h.ndim):
                np.cumsum(h,axis=j,dtype=h.dtype,out=h)
            assert int(h.flat[-1])==sum(map(int,W[sel]))
            low=(h<=3)
            hist+=np.bincount(h[low],minlength=4)
            top=low.copy()
            if y in upper_x:
                top &= ~upper_x[y]
            if upper_y is not None:
                top &= ~upper_y
            for j in range(h.ndim):
                a=(slice(None),)*j+(slice(None,-1),)
                b=(slice(None),)*j+(slice(1,None),)
                top[a] &= ~low[b]
            idx=np.nonzero(top)
            if len(idx[0]):
                tops.extend((x,y,*map(int,v),int(c)) for v,c in zip(zip(*idx),h[idx]))
            upper_x[y]=upper_y=low
    return cap.tolist(),hist.tolist(),tops

def wall(z):
    return sum(z[i]==z[j] for i in range(8) for j in range(i))

def audit(s,t,cap,tops):
    H=p.load("horns.pkl")
    A=np.array([v[4] for v in H],dtype=np.int32)
    K=np.array([[i in v[3] for i in range(8)] for v in H],dtype=np.int32)
    mid=np.array([2<=v[0]<=6 for v in H])
    def hc(u):
        d=np.array(p.deficit(s,u),dtype=np.int32)
        return K@(d[1:]-d[:-1])+max(0,u-6)*(A[:,3]+A[:,10])
    h0=hc(t)
    jump=hc(t+1)-h0 if t==6 else np.zeros_like(h0)
    assert np.min(A)>=0 and min(jump)>=0 and min(h0)>s+1-64
    # In the stabilized case t=6+64 satisfies every positively sloped
    # Horn inequality, even at zero residual gaps. Likewise a saturated
    # gap increment of 64 settles every inequality depending on it.
    T=t+64*(t==6)
    Hc=hc(T)
    stages=np.zeros((5,4),dtype=np.int64)
    survivors=[]
    for row in tops:
        *g,c=row
        stages[0,c]+=1
        G=[v+64*(v==m) for v,m in zip(g,cap)]
        l,m,n=p.build_boundary(s,T,G)
        if min(n)<0 or any(a<b for a,b in zip(n,n[1:])):
            continue
        stages[1,c]+=1
        costs=tuple(map(wall,(l,m,n)))
        if max(costs)>9 or sum(costs)>13:
            continue
        stages[2,c]+=1
        slacks=A@np.array(G,dtype=np.int32)+Hc
        if min(slacks)<s:
            continue
        assert min(slacks)==s
        stages[3,c]+=1
        if s==1 and min(slacks[mid])<2:
            continue
        stages[4,c]+=1
        survivors.append((g,c,T,l,m,n,costs))
    return stages.tolist(),survivors

def run(s,t):
    tm=monotonic()
    cap,hist,tops=maximal_low(s,t)
    stages,survivors=audit(s,t,cap,tops)
    p.save(f"tops{s}_{t}.pkl",(cap,hist,tops,stages,survivors))
    print("s,t_start",s,t,"grid",int(np.prod(np.array(cap)+1)),
          "counts 0,1,2,3",hist,"maximal cells by stage [all,partition,cost,Horn,middle]",
          stages,"survivors",survivors[:2],"seconds",round(monotonic()-tm,2),flush=True)
'''
(work/"screen.py").write_text(src)
from screen import run
for t in (4,5,6):
    run(1,t)
```
