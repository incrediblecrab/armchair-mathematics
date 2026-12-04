```python
from collections import Counter
from itertools import combinations_with_replacement
from functools import lru_cache
import time, numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Keep the C_L intact. In the first relaxation each cycle has just the three
# local orbits empty, one vertex, one edge. The degrees between consecutive
# orbits are (L,1) and (2,2), irrespective of L. The latter is (1,2) for
# a matching edge. In the stronger chart add EVERY local two-vertex orbit
# and every local three-vertex orbit containing an edge. No invariance is
# assumed of the colors: uniform directed incidences have uniform marginals.
@lru_cache(None)
def component(L,mode):
    if L==1:
        return (0,1), ({1:1},{0:1})
    if L==2 or mode==0:
        return (0,1,3), ({1:L},{0:1,2:min(2,L-1)},{1:2})
    mask=(1<<L)-1
    def canon(x):
        y=int(f'{x:0{L}b}'[::-1],2)
        best=x
        for _ in range(L):
            best=min(best,x,y)
            x=((x<<1)&mask)|(x>>(L-1))
            y=((y<<1)&mask)|(y>>(L-1))
        return best
    reps={0,1}
    for j in range(1,L):
        reps.add(canon(1|(1<<j)))
    for j in range(2,L):
        reps.add(canon(3|(1<<j)))
    reps=tuple(sorted(reps)); idx={x:i for i,x in enumerate(reps)}
    adj=[]
    for x in reps:
        out=Counter()
        for j in range(L):
            y=x^(1<<j)
            if y.bit_count()>3: continue
            z=canon(y)
            if z in idx: out[idx[z]]+=1
        adj.append(out)
    return reps,tuple(adj)

def chart(a,e,L,R,mode):
    counts=Counter(L)
    if a: counts[1]=a
    if e: counts[2]=e
    start=[]; kinds=[]
    for l,m in sorted(counts.items()):
        reps,adj=component(l,mode)
        kinds.append((len(start),l,reps,adj))
        start.extend([m]+[0]*(len(reps)-1))
    start=tuple(start)
    # Index smaller orbits first; no traversal of labeled cube inputs.
    states=[start]; depths=[0]; ind={start:0}; arcs={}
    for i,st in enumerate(states):
        if depths[i]>=R: break
        for off,l,reps,adj in kinds:
            for j,x in enumerate(reps):
                if not st[off+j]: continue
                for k,d in adj[j].items():
                    if reps[k].bit_count()!=1+x.bit_count(): continue
                    v=list(st);v[off+j]-=1;v[off+k]+=1;v=tuple(v)
                    h=ind.get(v)
                    if h is None:
                        h=ind[v]=len(states);states.append(v);depths.append(depths[i]+1)
                    assert (i,h) not in arcs
                    arcs[i,h]=st[off+j]*d
                    arcs[h,i]=v[off+k]*adj[k][j]
    pin={0:0}
    for off,l,reps,adj in kinds:
        for j,x in enumerate(reps):
            if x not in (1,3): continue
            v=list(start);v[off]-=1;v[off+j]+=1
            pin[ind[tuple(v)]]=int(l==1 or x==3)
    return len(states),arcs,pin

# Cutting planes directly in orbit means. At any source i and for ANY selected
# neighbor list J, sum d_ij*(p_j-p_i) <= 4*(1-p_i), and likewise in reverse
# color sign <= 4*p_i. A contradiction for ANY finite subset of these rows
# suffices. Rounded duals checked using Python integer arithmetic (box bound).
def run(a,e,L,R,mode,limit):
    n,ar,pin=chart(a,e,L,R,mode)
    adj=[[] for _ in range(n)]
    for (i,j),d in ar.items(): adj[i].append((j,d))
    bounds=[(0,1)]*n+[(0,None)]
    for i,c in pin.items(): bounds[i]=(c,c)
    cost=np.zeros(n+1);cost[-1]=1
    p=np.full(n,0.5)
    for i,c in pin.items(): p[i]=c
    slack=0.
    rs=[];cs=[];vs=[];rhs=[];seen=set()
    end=time.monotonic()+limit
    for it in range(60):
        before=len(rhs)
        for i,ng in enumerate(adj):
            for sign in (1,-1):
                chosen=[(j,d) for j,d in ng if sign*(p[j]-p[i])>1e-9]
                cap=4*(1-p[i] if sign==1 else p[i])
                if sum(d*sign*(p[j]-p[i]) for j,d in chosen)<=cap+slack+1e-8: continue
                key=(i,sign,tuple(j for j,d in chosen))
                if key in seen: continue
                seen.add(key);r=len(rhs)
                for j,d in chosen: rs.append(r);cs.append(j);vs.append(sign*d)
                rs.extend((r,r));cs.extend((i,n));vs.extend((sign*(4-sum(d for j,d in chosen)),-1))
                rhs.append(4 if sign==1 else 0)
        if len(rhs)==before: return 'zero' if slack<1e-7 else 'uncertified'
        remain=end-time.monotonic()
        if remain<=0: return 'timeout'
        A=coo_matrix((np.array(vs,dtype=np.int64),(rs,cs)),shape=(len(rhs),n+1)).tocsr()
        sol=linprog(cost,A_ub=A,b_ub=rhs,bounds=bounds,method='highs',
                    options={'time_limit':max(.02,remain)})
        if sol.status!=0: return 'timeout'
        slack=sol.fun;p=sol.x[:n]
        if slack>1e-8:
            for scale in (10**5,10**8,10**11):
                lam=[max(0,round(-float(x)*scale)) for x in sol.ineqlin.marginals]
                c=[0]*n
                for r,j,v in zip(rs,cs,vs):
                    if j<n: c[j]+=int(v)*lam[r]
                lb=sum(v*(lo if v>=0 else hi) for v,(lo,hi) in zip(c,bounds))
                ub=sum(b*l for b,l in zip(rhs,lam))
                if lb>ub:
                    return ('CERT',n,len(rhs),sum(x>0 for x in lam),lb,ub)
            return 'uncertified'
    return 'iterations'

# Only the three previously unresolved families. First test the cheapest
# charts for EVERY profile, before spending time on the stronger charts.
pending=sorted((a,(33-2*a-sum(L))//2,L) for a,t in [(0,3),(0,5),(1,3)]
               for L in combinations_with_replacement(range(3,30,2),t)
               if sum(L)<=33-2*a)
start=time.monotonic()
for mode,R,limit in [(0,5,1.8),(0,7,2.0),(1,5,4.0),(1,6,6.0)]:
    results=Counter();new=[];examples={};old=len(pending)
    for i,(a,e,L) in enumerate(pending):
        if time.monotonic()-start>273:
            new+=pending[i:];break
        out=run(a,e,L,R,mode,limit)
        if isinstance(out,tuple):
            results[(a,len(L),'cert')]+=1
            examples.setdefault((a,len(L)),((a,e,L),out))
        else:
            results[(a,len(L),out)]+=1;new.append((a,e,L))
    pending=new
    print("mode,R",mode,R,"before",old,"after",len(new),
          "results",dict(results),"sample exact gaps",examples,flush=True)
    if not pending or time.monotonic()-start>273: break
print("Remaining (a,t,e) histogram",sorted(Counter((a,len(L),e) for a,e,L in pending).items()))
print("Remaining profiles" if len(pending)<=60 else "First 30 remaining",
      pending if len(pending)<=60 else pending[:30])
```
