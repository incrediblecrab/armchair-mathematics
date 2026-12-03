```python
from itertools import combinations as C
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from math import comb

# Strengthen the edge-budget obstruction for ALL endpoint cases by
# coupling the blue-neighbourhood tests at different vertices. In
# particular the local type at a=19's endpoint must participate in
# the *same* degree distribution as every vertex of its red prefix.
# No order symmetry, sample, or unverified floating bound is used.
def cap(n):
    return sum(max(n-j,0) for j in (1,2,3,4))

def tur(n,k):
    q,r=divmod(n,k)
    return (k-r)*comb(q,2)+r*comb(q+1,2)

L={2:[comb(n,2) for n in range(6)],
   3:[comb(n,2)-min(n*n//4,5*n//2,(7*n-25)//2 if n>10 else 1000)
      for n in range(13)],
   4:[tur(n,3) for n in range(19)]}
L[4][16:]=[39,47,58]
N={1:0,2:5,3:12,4:18}
def ceildiv(x,y): return -((-x)//y)

# Enumerate all (d,h,q) at a root v: d=blue degree, h=# blue edges
# in H=N_blue(v), q=# blue edges in R=N_red(v). The cross count c
# follows by subtraction. A blue clique of size 5 in H is impossible.
# Blue triangle counts through individual edges of H and R give
# additional local constraints even for d too large for graph_atlas.
import networkx as nx
atlas={d:[] for d in range(8)}
for gid,G in enumerate(nx.graph_atlas_g()):
    d=len(G)
    H=tuple(sum(1<<j for j in G[i]) for i in range(d))
    full=(1<<d)-1
    redcl=[s for s in range(1,1<<d) if all(not (H[i]&s) for i in range(d) if s>>i&1)]
    if not any(all(H[i]>>j&1 for i,j in C(t,2)) for t in C(range(d),5)):
        atlas[d].append((gid,H,redcl,G.number_of_edges()))

from functools import lru_cache
@lru_cache(None)
def shape(k,n,d,delta,gid):
    _,H,cl,h=next(t for t in atlas[d] if t[0]==gid)
    if any(s.bit_count()>=k for s in cl): return None
    r=n-1-d
    # z_i = blue degree into R of the ith blue neighbour of v.
    # Return all necessary inequalities on the z_i, sorted into
    # buckets by last variable so exact bounded search can prune.
    tests=[[] for _ in range(d)]
    for s in cl:
        u=s
        for i in range(d):
            if s>>i&1:u|=H[i]
        hcommon=d-u.bit_count()
        sz=s.bit_count()
        bound=N[k-sz]
        if sz==1:bound=min(bound,n-1-delta)
        need=max(0,r+hcommon-bound)
        inds=tuple(i for i in range(d) if s>>i&1)
        if need:tests[inds[-1]].append((inds[:-1],need))
    return tests

@lru_cache(None)
def mincross(k,n,d,delta,gid):
    tests=shape(k,n,d,delta,gid)
    if tests is None:return 10000
    r=n-1-d
    # Integer cover search; a feasible vector of cost g is an upper
    # bound, not a lower certificate. Exhaust all smaller budgets.
    def feasible(limit):
        z=[0]*d
        def rec(i,left):
            if i==d:return True
            lo=max([0]+[v-sum(z[j] for j in s) for s,v in tests[i]])
            for w in range(lo,min(left,r)+1):
                z[i]=w
                if rec(i+1,left-w):return True
            return False
        return rec(0,limit)
    # Only small cross budgets matter. Failure at the cutoff certifies
    # the cutoff + 1 as a valid lower bound, even if exact min is larger.
    ub=min(24,r*d)
    if not feasible(ub):return ub+1
    lo=-1
    while ub-lo>1:
        mi=(ub+lo)//2
        if feasible(mi):ub=mi
        else:lo=mi
    return ub

def types(n,k,e,delta):
    out=[]
    for d in range(delta,n):
        r=n-1-d
        if r>N[k-1] or d+(n-1)*delta>2*e:continue
        mh={}
        if d<=7:
            for gid,H,cl,h in atlas[d]:
                mc=mincross(k,n,d,delta,gid)
                mh[h]=min(mh.get(h,10000),mc)
        else:
            # H is red-Kk-free, blue-K5-free, and ordered AP6-free.
            for h in range(tur(d,k-1),min(cap(d),comb(d,2)-tur(d,4))+1):
                mh[h]=0
        for h,mc in mh.items():
            for q in range(L[k-1][r],cap(r)+1):
                c=e-d-h-q
                if not (mc<=c<=r*d):continue
                if 2*q+c<r*delta or 2*h+c+d<d*delta:continue
                out.append((d,h,q))
    return out

# Feasibility of a necessary whole-graph linear system:
#   x_t = number of vertices of local type t.
#   y_ij = oriented number of blue edges from degree i to degree j.
#   sum_j j*y_ij = sum_{t of degree i} (e+h_t-q_t)*x_t.
# This uses e+h-q = sum_{u blue to v} d(u), not an approximation.
# Pair capacities are tightened by conditioning on actual degree
# counts using integer branching when the fractional relaxation survives.
def system(n,e,delta,ts):
    ds=sorted({d for d,h,q in ts})
    if delta not in ds:return None
    D=len(ds); nt=len(ts)
    keys=list(C(ds,2))+[(d,d) for d in ds]
    col={p:nt+i for i,p in enumerate(keys)}
    nv=nt+len(keys)
    rows=[]; rhs=[]
    def add(vals,b):
        v=np.zeros(nv,dtype=np.int64)
        for i,x in vals:v[i]+=x
        rows.append(v);rhs.append(b)
    def eq(vals,b):
        vals=list(vals);add(vals,b);add([(i,-x) for i,x in vals],-b)
    eq(((i,1) for i in range(nt)),n)
    eq(((i,t[0]) for i,t in enumerate(ts)),2*e)
    for d in ds:
        ids=[i for i,t in enumerate(ts) if t[0]==d]
        edge=lambda j:col[tuple(sorted((d,j)))]
        eq([(edge(j),1+(j==d)) for j in ds]+[(i,-d) for i in ids],0)
        eq([(edge(j),j*(1+(j==d))) for j in ds]+
           [(i,-(e+ts[i][1]-ts[i][2])) for i in ids],0)
    add([(i,-1) for i,t in enumerate(ts) if t[0]==delta],-1)
    # Counts in degree classes have cheap absolute upper bounds
    # from the total degree surplus over minimum degree delta.
    ub={j:min(n,(2*e-n*delta)//(j-delta)) if j>delta else n for j in ds}
    for i,j in keys:
        v=col[i,j]
        for x,y in set(((i,j),(j,i))):
            add([(v,1+(x==y))]+[(a,-(ub[y]-(x==y)))
                for a,t in enumerate(ts) if t[0]==x],0)
    return ds,col,np.array(rows),np.array(rhs,dtype=np.int64)

def test(n,e,delta,ts,maxnodes):
    data=system(n,e,delta,ts)
    if data is None:return "excluded",0,0
    ds,col,A0,b0=data
    nt=len(ts); nv=A0.shape[1]
    inds={d:np.array([i for i,t in enumerate(ts) if t[0]==d],dtype=int) for d in ds}
    scales=(10**4,10**6)
    upper=np.array([n]*nt+[e]*len(col)+[10000],dtype=np.int64)
    stats=[0,0]
    def rec(bounds):
        if stats[0]>=maxnodes:return "node limit"
        stats[0]+=1
        ar=[];br=[]
        def add(vec,b):
            ar.append(vec);br.append(b)
        for d,(l,h) in bounds.items():
            v=np.zeros(nv,dtype=np.int64);v[inds[d]]=1
            add(v,h);add(-v,-l)
        for (i,j),idx in col.items():
            u,v=bounds[i][1],bounds[j][1]
            row=np.zeros(nv,dtype=np.int64);row[idx]=1
            add(row,comb(u,2) if i==j else u*v)
            for x,y in set(((i,j),(j,i))):
                row=np.zeros(nv,dtype=np.int64);row[idx]=1+(x==y)
                row[inds[x]]=-(bounds[y][1]-(x==y))
                add(row,0)
        A=np.vstack([A0,ar]);b=np.r_[b0,np.array(br,dtype=np.int64)]
        A=np.column_stack([A,-np.ones(len(A),dtype=np.int64)])
        c=np.zeros(nv+1,dtype=np.int64);c[-1]=1
        res=linprog(c,A_ub=A,b_ub=b,method="highs")
        assert res.success
        if res.fun>1e-8:
            for scale in scales:
                y=np.minimum(0,np.rint(res.ineqlin.marginals*scale).astype(np.int64))
                residual=c*scale-y@A
                if int(y@b)+int(np.minimum(residual,0)@upper)>0:
                    stats[1]+=1
                    return "excluded"
            return "unchecked dual"
        counts={d:sum(res.x[i] for i in ids) for d,ids in inds.items()}
        # If all degree-class counts are integers, test exact pair
        # capacities with those counts before reporting survival.
        if all(abs(x-round(x))<1e-6 for x in counts.values()):
            if all(res.x[j]<= (comb(round(counts[u]),2) if u==v
                               else round(counts[u])*round(counts[v]))+1e-6
                   for (u,v),j in col.items()):
                return "LP survives"
        options=[d for d in ds if bounds[d][0]<bounds[d][1]]
        if not options:return "LP survives"
        d=max(options,key=lambda d:(abs(counts[d]-round(counts[d])),
                                   -bounds[d][1]+bounds[d][0]))
        lo,hi=bounds[d]
        mid=max(lo,min(hi-1,int(np.floor(counts[d]))))
        for interval in ((lo,mid),(mid+1,hi)):
            nxt=bounds.copy();nxt[d]=interval
            ans=rec(nxt)
            if ans!="excluded":return ans
        return "excluded"
    b={d:(int(d==delta),min(n,(2*e-n*delta)//(d-delta)) if d>delta else n)
       for d in ds}
    ans=rec(b)
    return ans,*stats

from time import monotonic
start=monotonic()
for n,k,first in [(17,4,47),(18,4,58),(25,5,87)]:
    improved=first
    for e in range(first,cap(n)+1):
        outcomes=[]
        for delta in range(max(0,n-1-N[k-1]),2*e//n+1):
            ts=types(n,k,e,delta)
            ans,nodes,checked=test(n,e,delta,ts,60)
            outcomes.append(ans)
            print("n",n,"edges",e,"min degree",delta,"local triples",len(ts),
                  "whole-graph status",ans,"LP nodes",nodes,"exact infeasible duals",checked,
                  flush=True)
        if all(v=="excluded" for v in outcomes):
            if improved==e:improved=e+1
        elif n<25:break
        if monotonic()-start>235:break
    if n<25:L[k][n]=improved
    print("certified lower bound",n,improved,"versus peeling cap",cap(n),flush=True)
    if improved>cap(n):
        print("unrestricted obstruction at",n,"for red K",k,"and blue AP6",flush=True)
    if monotonic()-start>235:break
```
