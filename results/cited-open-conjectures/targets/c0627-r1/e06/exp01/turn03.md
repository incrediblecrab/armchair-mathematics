```python
import itertools as it
import time
from random import Random
import numpy as np

A = np.array([(0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1)])
w = np.array([-1,1,1,1,-2])
I = np.array([[(m>>i)&1 for i in range(5)] for m in range(1,31)])
grid = list(it.product(range(5), repeat=2))
steps = [4**i for i in range(6)]
ALL = (1<<4096)-1
wrap = [sum(1<<x for x in range(4096) if (x//s)%4==0) for s in steps]
G = {p:tuple(i for i,b in enumerate((*A[p[0]],*A[p[1]])) if b) for p in grid}

def shift(x,g):
    if x==0 or x==ALL: return x
    for i in g:
        z=x&wrap[i]
        x=((x^z)>>steps[i]) | (z<<(3*steps[i]))
    return x

def tables(E):
    a=np.zeros(1,dtype=np.int64)
    cap=np.zeros((5,5),dtype=int)
    for i,j in E:
        cap[i,j]=3
        v=(1<<48)+sum(1<<(8*d) for d in G[i,j])
        a=np.concatenate((a,a+v))
    a=a[(a & sum(1<<(8*d) for d in range(7)))==0]
    code=sum(((-(a>>(8*d+1))&3)<<(2*d)) for d in range(6))
    even=[0]*25
    for z in np.unique((24-(a>>49))*4096+code).tolist():
        even[z//4096]|=1<<(z%4096)
    def margins(c):
        out=[[] for _ in range(25)]
        for h in range(4):
            for v in it.product(*(range(int(d),int(b)+1,4) for d,b in zip(h*w%4,c))):
                out[24-sum(v)//4].append(v)
        return [np.array(x,dtype=int).reshape(-1,5) for x in out]
    full=[0]*25
    cut=I@cap
    for t,(R,C) in enumerate(zip(margins(cap.sum(1)),margins(cap.sum(0)))):
        if not len(R) or not len(C): continue
        r=(-(R@A//4)%4)@np.array([1,4,16])
        c=(-(C@A//4)%4)@np.array([1,4,16])
        supply=R@I.T
        demand=np.minimum(cut[None,:,:],C[:,None,:]).sum(2)
        ok=np.ones((len(R),len(C)),dtype=bool)
        for k in range(30): ok &= supply[:,k,None]<=demand[None,:,k]
        x,y=np.nonzero(ok)
        for z in np.unique(r[x]+64*c[y]).tolist(): full[t]|=1<<z
    assert all(not (x&~y) for x,y in zip(even,full))
    return even,full

# B=2*1_H+1_Q with H and Q arbitrary independent sets of prescribed sizes.
# For the LAST phase, lower-bound the states winning for every placement of
# its flags. Each block's pattern is revealed before choosing its counts.
def expand(L,g,b):
    v=L
    for _ in range(b):
        v=[x if x==ALL or not y else x|shift(y,g) for x,y in zip(L,v[1:]+[0])]
    return v

def phase(E,L,size,b,block,prior_mass):
    n=len(E)
    D={0:L}
    for lo in reversed(range(0,n,block)):
        pts=E[lo:lo+block]
        k=len(pts)
        H={}
        for m in range(max(0,size-lo),min(size,n-lo)+1):
            upto=min(24,prior_mass+b*(size-m))
            win=[ALL]*(upto+1)
            for s in range(max(0,m-(n-lo-k)),min(m,k)+1):
                old=D[m-s]
                for pattern in it.combinations(pts,s):
                    opt=old
                    for p in pattern: opt=expand(opt,G[p],b)
                    win=[x&y for x,y in zip(win,opt)]
                    if not any(win): break
                if not any(win): break
            H[m]=win
        D=H
    return D[size]

def root(E,L,h,block):
    a=33-2*h
    for first,second in [((a,1),(h,2)),((h,2),(a,1))]:
        n,b=first
        K=phase(E,L,*second,block,n*b)
        if K[0]&1: return 1
        if any(K) and phase(E,K,n,b,block,0)[0]&1: return 2
    return 0

rng=Random(330018)
holes=[grid[:7],[(i,i) for i in range(5)]+[(0,1),(1,0)],
       [(i,j) for i in (0,4) for j in (0,1,4)]+[(1,4)],
       [(i,4) for i in range(5)]+[(4,1),(4,2)]]+[rng.sample(grid,7) for _ in range(4)]
for missing in holes:
    start=time.monotonic()
    E=[p for p in grid if p not in missing]
    e,f=tables(E)
    rng.shuffle(E)
    result=[]
    for h in range(8,13):
        win='-'
        for L,name,b in [(e,'e',1),(f,'f',1),(f,'f',2),(f,'f',3)]:
            v=root(E,L,h,b)
            if v:
                win=(name,b,v)
                break
        result.append(win)
    print("holes",[5*i+j for i,j in missing],"h=8..12",result,
          "seconds",round(time.monotonic()-start,2),flush=True)
```
