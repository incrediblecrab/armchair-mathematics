```python
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Remove the dependence on the previously reported integral bs<=15 theorem.
# If rounded size b>=17, keep just 17 singleton/matching blocks. If b=16
# with fractional mass >16, retain one odd cycle and round all the others:
# 2a+2e+L=33. First try to exclude size 16 even without the extra cycle.
@lru_cache(None)
def local(L,mode):
    if L==1: return (0,1), ({1:1},{0:1})
    if mode==0 or L==2: return (0,1,3), ({1:L},{0:1,2:min(2,L-1)},{1:2})
    mask=(1<<L)-1
    @lru_cache(None)
    def canon(x):
        y=int(f'{x:0{L}b}'[::-1],2); best=x
        for _ in range(L):
            best=min(best,x,y)
            x=((x<<1)&mask)|(x>>(L-1))
            y=((y<<1)&mask)|(y>>(L-1))
        return best
    reps={0,1}
    for j in range(1,L): reps.add(canon(1|(1<<j)))
    for j in range(2,L): reps.add(canon(3|(1<<j)))
    reps=tuple(sorted(reps)); idx={z:i for i,z in enumerate(reps)}
    adj=[]
    for z in reps:
        out=Counter()
        for j in range(L):
            y=z^(1<<j)
            if y.bit_count()<=3 and canon(y) in idx: out[idx[canon(y)]]+=1
        adj.append(out)
    return reps,adj

def chart(a,e,L,R,mode):
    kinds=[];start=[]
    for l,m in [(1,a),(2,e),(L,int(L>0))]:
        if not m:continue
        rep,adj=local(l,mode)
        kinds.append((len(start),l,rep,adj))
        start.extend([m]+[0]*(len(rep)-1))
    start=tuple(start);states=[start];ix={start:0};dep=[0];ar={}
    for i,st in enumerate(states):
        if dep[i]>=R:break
        for off,l,rep,adj in kinds:
            for j,x in enumerate(rep):
                if not st[off+j]:continue
                for k,d in adj[j].items():
                    if rep[k].bit_count()!=1+x.bit_count():continue
                    v=list(st);v[off+j]-=1;v[off+k]+=1;v=tuple(v)
                    if v not in ix:
                        ix[v]=len(states);states.append(v);dep.append(dep[i]+1)
                    h=ix[v]
                    assert (i,h) not in ar
                    ar[i,h]=st[off+j]*d; ar[h,i]=v[off+k]*adj[k][j]
    pin={0:0}
    for off,l,rep,_ in kinds:
        for j,x in enumerate(rep):
            if x not in (1,3):continue
            u=list(start);u[off]-=1;u[off+j]+=1
            pin[ix[tuple(u)]]=int(l==1 or x==3)
    return states,ar,pin

def solve(a,e,L,R,mode,limit=9):
    states,ar,pin=chart(a,e,L,R,mode); n=len(states)
    adj=[[] for _ in states]
    for (i,j),d in ar.items():adj[i].append((j,d))
    lo=[pin.get(i,0) for i in range(n)]
    hi=[pin.get(i,1) for i in range(n)]
    bd=list(zip(lo,hi))+[(0,None)]
    obj=[0]*n+[1]; p=np.array([(u+v)/2 for u,v in bd[:n]])
    eps=0;rows=[];seen=set();deadline=monotonic()+limit
    for _ in range(120):
        prev=len(rows)
        for i,nb in enumerate(adj):
            for sg in (-1,1):
                J=tuple((j,d) for j,d in nb if sg*(p[j]-p[i])>1e-10)
                cap=4*(1-p[i] if sg==1 else p[i])
                if sum(d*sg*(p[j]-p[i]) for j,d in J)<=cap+eps+2e-8:continue
                key=i,sg,J
                if key not in seen:
                    seen.add(key);rows.append(key)
        if prev==len(rows):return ('no separation',n,len(rows))
        rs=[];cs=[];vs=[];rhs=[]
        for r,(i,sg,J) in enumerate(rows):
            rhs.append(4 if sg==1 else 0)
            for j,d in J:rs.append(r);cs.append(j);vs.append(sg*d)
            rs.extend((r,r));cs.extend((i,n));vs.extend((sg*(4-sum(d for j,d in J)),-1))
        A=coo_matrix((vs,(rs,cs)),shape=(len(rows),n+1)).tocsr()
        remain=deadline-monotonic()
        if remain<=0:return ('timeout',n)
        sol=linprog(obj,A_ub=A,b_ub=rhs,bounds=bd,method='highs',
                    options={'time_limit':max(.01,remain)})
        if sol.status:return ('status',sol.status,n)
        eps=sol.fun;p=sol.x[:-1]
        if eps>1e-9:
            for scale in (10**5,10**8,10**11):
                w=[max(0,round(-float(t)*scale)) for t in sol.ineqlin.marginals]
                c=[0]*n
                for r,j,v in zip(rs,cs,vs):
                    if j<n:c[j]+=w[r]*v
                low=sum(v*(lo[i] if v>=0 else hi[i]) for i,v in enumerate(c))
                high=sum(u*v for u,v in zip(w,rhs))
                if low>high:return ('CERT',n,sum(bool(u) for u in w),low,high)
            return ('uncertified',eps)
    return ('iterations',n)

need=[]
for a in range(5):
    for b in (16,17):
        for R in (4,5,7,10,2*b-a):
            res=solve(a,b-a,0,R,0)
            if res[0]=='CERT':break
        print('matching a,b,R',a,b,R,res,flush=True)
        if b==16 and res[0]!='CERT':need.append(a)
        if b==16 and res[0]=='CERT':break
remaining=[(a,(33-2*a-L)//2,L) for a in need for L in range(3,34-2*a,2)]
for mode,R in [(0,4),(0,5),(0,7),(1,5),(1,6),(1,7),(1,9)]:
    nxt=[];out=Counter();examples={}
    for a,e,L in remaining:
        res=solve(a,e,L,R,mode)
        out[a,res[0]]+=1
        if res[0]!='CERT':nxt.append((a,e,L))
        else:examples.setdefault(a,((a,e,L),res))
    print('one cycle',mode,R,dict(out),'examples',examples,flush=True)
    remaining=nxt
    if not remaining:break
print('unresolved one-cycle profiles',remaining)
```
