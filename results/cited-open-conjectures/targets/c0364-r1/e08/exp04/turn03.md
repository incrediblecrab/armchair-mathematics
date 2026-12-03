```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from time import monotonic
import numpy as np

def delta(s,t):
    return (0,s,2,3,t,3,2,s,0)

def lr(l,m,n,cap=2):
    if any(x>y for x,y in zip(l,n)) or sum(n)!=sum(l)+sum(m):
        return 0
    cells=[(i,j) for i in range(len(n)) for j in range(n[i]-1,l[i]-1,-1)]
    tab={}
    used=[0]*len(m)
    def visit(k):
        if k==len(cells):
            return 1
        i,j=cells[k]
        ans=0
        for a in range(1+tab.get((i-1,j),-1),1+min(i,tab.get((i,j+1),i))):
            if used[a]>=m[a] or (a and used[a]>=used[a-1]):
                continue
            tab[i,j]=a
            used[a]+=1
            ans+=visit(k+1)
            used[a]-=1
            del tab[i,j]
            if ans>=cap:
                return cap
        return ans
    return visit(0)

def horn_arrays():
    A,K,R=[],[],[]
    for r in range(1,8):
        subs=list(combinations(range(8),r))
        shp={I:tuple(a-j for j,a in reversed(list(enumerate(I)))) for I in subs}
        pre={I:tuple(sum(x<=j for x in I) for j in range(7)) for I in subs}
        sizes=defaultdict(list)
        for U in subs:
            sizes[sum(shp[U])].append(U)
        for I,J in product(subs,repeat=2):
            for U in sizes[sum(shp[I])+sum(shp[J])]:
                if lr(shp[I],shp[J],shp[U])==1:
                    A.append([x-y for S in (I,J) for x,y in zip(pre[S],pre[U])])
                    K.append([int(i in U) for i in range(8)])
                    R.append(r)
    A,K,R=(np.asarray(a,dtype=np.int32) for a in (A,K,R))
    assert len(R)==8499 and A.min()>=0
    return A,K,R

def requirements(s,t):
    d=delta(s,t)
    @lru_cache(None)
    def edges(i,p):
        out=[]
        for old in product(*(range(min(d[i],x)+1) for x in p)):
            z=d[i]-sum(old)
            if z>=0:
                q=old+(z,)
                n=tuple(a-b for a,b in zip(p,old))
                b=tuple(max(0,x-y) for x,y in zip(p,q[1:]))
                out.append((q,n,b))
        return out
    hist=Counter()
    def visit(i,p,prev,L,B):
        if i==9:
            hist[L+B]+=1
            return
        for q,n,b in edges(i,p):
            if i>=2:
                z=max(sum(n[:j+1])-sum(prev[:j]) for j in range(i-1))
                l=L+(max(0,z),)
            else:
                l=L
            bb=tuple(map(max,zip(B,b)))+B[len(b):]
            visit(i+1,q,n,l,bb)
    visit(1,(),(),(),(0,)*7)
    return hist

def maximal_low(P):
    R=np.array(list(P),dtype=np.int16)
    W=np.array(list(P.values()),dtype=np.uint16)
    assert sum(map(int,W))<65536
    cap=R.max(axis=0).astype(np.int32)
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
            tops.extend((x,y,*map(int,v),int(c)) for v,c in zip(zip(*idx),h[idx]))
            upper_x[y]=upper_y=low
    return cap,hist,tops

def wall(gaps):
    w=run=0
    for v in gaps:
        run=run+1 if v==0 else 0
        w+=run
    return w

def audit(s,t,cap,tops,A,K,R):
    def constants(u):
        d=np.asarray(delta(s,u),dtype=np.int32)
        e=max(0,u-6)
        cH=K@(d[1:]-d[:-1])+e*(A[:,3]+A[:,10])
        cN=d[:-2]-2*d[1:-1]+d[2:]
        cN[3]+=2*e
        return cH,cN
    h0,n0=constants(t)
    T=t+64 if t==6 else t
    h,n=constants(T)
    if t==6:
        h1,n1=constants(7)
        assert np.all(h1>=h0) and np.all(n1>=n0)
        assert np.array_equal(h-h0,64*(h1-h0)) and np.array_equal(n-n0,64*(n1-n0))
    # Every test has nonnegative integer slopes. A nonzero slope times
    # 64 suffices for strict positivity, even above the worst constant.
    assert h0.min()+64>=s+1 and n0.min()+64>=1
    mid=(R>=2)&(R<=6)
    stages=np.zeros((5,4),dtype=np.int64)
    survivors=[]
    for row in tops:
        c=row[-1]
        stages[0,c]+=1
        g=np.array(row[:-1],dtype=np.int32)
        G=g+64*(g==cap).astype(np.int32)
        v=G[:7]+G[7:]+n
        if v.min()<0:
            continue
        stages[1,c]+=1
        a,b=G[:7].copy(),G[7:].copy()
        a[3]+=max(0,T-6)
        b[3]+=max(0,T-6)
        costs=tuple(map(wall,(a,b,v)))
        if max(costs)>9 or sum(costs)>13:
            continue
        stages[2,c]+=1
        slack=A@G+h
        if slack.min()<s:
            continue
        assert slack.min()==s
        stages[3,c]+=1
        if s==1 and slack[mid].min()<2:
            continue
        stages[4,c]+=1
        survivors.append((row,costs))
    return stages.tolist(),survivors

A,K,R=horn_arrays()
print("Horn counts",np.bincount(R)[1:].tolist(),flush=True)
for s in (1,2):
    for t in (4,5,6):
        start=monotonic()
        P=requirements(s,t)
        cap,hist,tops=maximal_low(P)
        stages,survivors=audit(s,t,cap,tops,A,K,R)
        print("s,t_start",s,t,"paths",sum(P.values()),"requirement_vectors",len(P),
              "grid",int(np.prod(cap+1,dtype=np.int64)),"counts_0_to_3",hist.tolist(),
              "maxima_by_stage_all_partition_cost_Horn_middle",stages,
              "first_survivors",survivors[:3],"seconds",round(monotonic()-start,1),flush=True)
```
