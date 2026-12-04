```python
from collections import Counter
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# In C_(2r+1), three consecutive vertices support a P3 and the remaining
# 2r-2 vertices have a perfect matching. Alternatively take r independent
# edges and discard a vertex. Thus every residual profile contains the pins
# of a singles, b-a-k independent edges, k disjoint P3's for each 0<=k<=t,
# where b=(33-t)/2. This only drops pins, never adds any. Fix omitted bits
# to their base values; sensitivity cannot increase under this restriction.
#
# Types are singleton, independent edge, three-vertex path (center bit 1).
# The local group for the latter two is reversal of the bit order.
def local(w):
    def canon(x):
        return min(x,int(format(x,"0%db"%w)[::-1],2))
    reps=sorted(set(map(canon,range(1<<w))))
    adj=[Counter(reps.index(canon(x^(1<<j))) for j in range(w)) for x in reps]
    return reps,adj

def chart(a,b,k,R):
    mult=[a,b-a-k,k]
    loc=[local(w) for w in (1,2,3)]
    offs=[0,len(loc[0][0]),len(loc[0][0])+len(loc[1][0])]
    start=tuple(v for m,(reps,_) in zip(mult,loc) for v in [m]+[0]*(len(reps)-1))
    states=[start]; index={start:0}; layer=[0]
    arcs={}
    for i,st in enumerate(states):
        if layer[i]>=R: break
        for off,(rep,adj) in zip(offs,loc):
            for l,x in enumerate(rep):
                if not st[off+l]: continue
                for h,per in adj[l].items():
                    if rep[h].bit_count()!=x.bit_count()+1: continue
                    u=list(st); u[off+l]-=1; u[off+h]+=1; u=tuple(u)
                    if u not in index:
                        index[u]=len(states); states.append(u); layer.append(layer[i]+1)
                    j=index[u]
                    assert (i,j) not in arcs
                    arcs[i,j]=st[off+l]*per
                    arcs[j,i]=u[off+h]*adj[h][l]
    pins={0:0}
    for typ,(off,m,(rep,_)) in enumerate(zip(offs,mult,loc)):
        if not m: continue
        for l,x in enumerate(rep):
            if x.bit_count()==1: val=int(typ==0)
            elif (typ==1 and x==3) or (typ==2 and x in (3,6)): val=1
            else: continue
            u=list(start); u[off]-=1; u[off+l]+=1
            pins[index[tuple(u)]]=val
    return len(states),arcs,pins

def solve(a,b,k,R,limit=8):
    n,ar,pins=chart(a,b,k,R)
    M=n+len(ar)
    rs=[]; cs=[]; vs=[]
    def add(r,c,v):
        rs.append(r);cs.append(c);vs.append(v)
    for i in range(n):
        add(i,i,4); add(n+i,i,-4)
        add(i,M,-1); add(n+i,M,-1)
    for h,((i,j),deg) in enumerate(ar.items()):
        c=n+h; z=2*n+h
        add(i,c,deg);add(n+j,c,ar[j,i])
        add(z,j,1);add(z,i,-1);add(z,c,-1)
    A=coo_matrix((np.array(vs,dtype=np.int64),(rs,cs)),
                 shape=(2*n+len(ar),M+1)).tocsr()
    rhs=np.zeros(A.shape[0],dtype=np.int64);rhs[:n]=4
    bounds=[(0,1)]*M+[(0,None)]
    for i,v in pins.items(): bounds[i]=(v,v)
    cost=np.zeros(M+1);cost[M]=1
    sol=linprog(cost,A_ub=A,b_ub=rhs,bounds=bounds,method='highs',
                options={'time_limit':limit})
    if sol.status!=0: return ("status",sol.status,n)
    if sol.fun<1e-8: return ("zero numerical slack",n)
    for scale in (10**5,10**7,10**9):
        lam=np.maximum(0,np.rint(-scale*sol.ineqlin.marginals)).astype(np.int64)
        # Exclude overflow in *every* column sum, not just its net result.
        assert int(lam.max())*sum(abs(v) for v in vs)<2**63
        c=A[:,:M].T@lam
        lhs=sum(int(v)*(lo if v>=0 else hi) for v,(lo,hi) in zip(c,bounds))
        rhsval=4*sum(map(int,lam[:n]))
        if lhs>rhsval:
            return ("CERT",n,len(ar),scale,lhs,rhsval,int(np.count_nonzero(lam)))
    return ("uncertified",sol.fun,n)

start=time.monotonic()
remaining=[]
for a in range(5):
    for b,t in [(14,5),(15,3)]:
        done=False
        for R in (5,8,12,2*b-a):
            res=solve(a,b,0,R)
            if res[0]=="CERT":
                print("a,b,k,R",a,b,0,R,res,flush=True);done=True;break
        if not done:
            print("matching alone",a,b,res,flush=True)
            remaining.append((a,b,t))
for a,b,t in remaining:
    done=False
    for k in sorted(set([1,2,t])):
        for R in (5,6,7):
            if time.monotonic()-start>264: break
            res=solve(a,b,k,R,6)
            print("a,b,k,R",a,b,k,R,res,flush=True)
            if res[0]=="CERT": done=True;break
            if res[0]=="status": break
        if done or time.monotonic()-start>264: break
    if time.monotonic()-start>264: break
```
