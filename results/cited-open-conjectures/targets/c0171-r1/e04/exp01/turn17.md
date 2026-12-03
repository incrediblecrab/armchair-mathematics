```python
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
import numpy as np
import networkx as nx

# Apply both necessary bounds to the *unarmed* residual block B.
# Adding a leaf at v increases T=tr(N^2) by
# 2/(d+1)*(1-sum_{u~v} 1/d_u / d), hence cannot decrease T.
# It strictly increases R by the singleton bound. Consequently
# T(B)<21/4 and R(B)<r, whereas ecc_B(x)>=r-2 for every x.
# Root B at a maximum-degree vertex. The first level has EXACTLY
# Delta vertices, not just two; every interior level has at least two.
#
# For the full volume V_i of level i let W_i=V_(i-1)+V_i+V_(i+1).
# The SUM of the degrees of the neighbors of u in level i is at most
# W_i-d_u (simplicity). Jensen on 1/x and 1/sqrt(x) gives
# T_i >= V_i/(W_i-2) and R_i >= V_i/(2 sqrt(W_i-2)),
# where these are row contributions, with half weights for R.
# Also, if all degrees in level i and its two neighbors are <=U,
# then T_i>=a_i/U, where a_i is the population. A SECOND allocation
# of R to rows, w_uv*d_v/(d_u+d_v), gives R_i'>=a_i sqrt(2U)/(2+U).
# Both allocations sum to exactly R; mix them with a GLOBAL coefficient.
def audit(B):
    x = max(B,key=B.degree.__getitem__)
    levels = nx.single_source_shortest_path_length(B,x)
    D = max(levels.values())
    A = [sum(j==i for j in levels.values()) for i in range(D+1)]
    V = [sum(B.degree[u] for u,j in levels.items() if j==i) for i in range(D+1)]
    T=sum(Q(2,B.degree[u]*B.degree[v]) for u,v in B.edges())
    l=0
    for i in range(D+1):
        ids=range(max(0,i-1),min(D,i+1)+1)
        W=sum(V[j] for j in ids)
        U=max(B.degree[u] for u,j in levels.items() if j in ids)
        l+=max(Q(V[i],W-2),Q(A[i],U))
    assert l<=T and A[1]==B.degree[x] and min(A[1:-1],default=2)>=2
    return (D,T,l)

for B in (nx.cycle_graph(18),nx.circular_ladder_graph(12),nx.grid_2d_graph(5,7)):
    print("Maximum-degree-root audit (depth, T, row lower bound):",audit(B))

# Integers only. Each real row cost is rounded DOWN in units of F.
# Bin a degree or volume by a closed interval. At each state also use
# simplicity and maximum degree to lower-bound the level population.
F=4096
M=23
def bins(lo,hi,div):
    a=[]
    while lo<=hi:
        up=min(hi,lo+lo//div)
        a.append((lo,up))
        lo=up+1
    return a
vb=[(0,0)]+bins(2,4*M*M-1,7)
L=np.array([v[0] for v in vb],dtype=np.int64)
H=np.array([v[1] for v in vb],dtype=np.int64)
K=len(L)
INF=10**14
@lru_cache(None)
def invsqrtfloor(x):
    return isqrt(F*F//x)
@lru_cache(None)
def cfloor(x):
    return isqrt(2*x*F*F//((x+2)**2))
sqrt_inv=np.array([invsqrtfloor(i or 1) for i in range(12*M*M+3)],dtype=np.int64)
coef=np.array([cfloor(max(i,2)) for i in range(M*M+2)],dtype=np.int64)

prev=L[:,None,None]
curr=L[None,:,None]
nxt=L[None,None,:]
whi=np.maximum(2,H[:,None,None]+H[None,:,None]+H[None,None,:]-2)

# A feasible path has one root row, one first-level row, ordinary
# interior rows and a terminal row. The terminal level may contain
# a single vertex. Use it as a relaxed neighbor population also when
# an ordinary row does not yet know whether its successor is terminal.
def rowcost(dlo,dhi,ap,ac,an,role):
    # ap/ac/an are lower population bounds; 0 means the absent level.
    U=np.maximum(2,np.minimum(dhi,np.maximum(
        np.where(ap>0,H[:,None,None]-2*(ap-1),0),
        np.maximum(np.where(ac>0,H[None,:,None]-2*(ac-1),0),
                   np.where(an>0,H[None,None,:]-2*(an-1),0)))))
    trace=np.maximum(curr*F//whi,ac*F//U)
    oriented=curr*sqrt_inv[whi]//2
    split=ac*coef[U]
    valid=np.ones((K,K,K),dtype=bool)
    for low,high,count in ((prev,H[:,None,None],ap),(curr,H[None,:,None],ac),
                           (nxt,H[None,None,:],an)):
        valid &= np.where(count>0,high>=2*count,low==0)
    if role=="root":
        valid &= (curr<=dhi)&(H[None,:,None]>=dlo)
    return trace,oriented,split,valid

def run():
    overall=set()
    # Delta <= |B|-1 <=r^2-1; additionally R(B)>=sqrt(Delta),
    # and population at least Delta+2D-2 for D>=2.
    for dl,dh in bins(2,M*M-1,6):
        possible={r for r in range(5,M+1)
                  if dl<r*r and (dl+2*(r-2)-2)*cfloor(dh)<F*r}
        if not possible:
            continue
        def pop(arr,m):
            return np.maximum(m,(arr+dh-1)//dh)
        root=rowcost(dl,dh,0,1,pop(nxt,dl),"root")
        one=rowcost(dl,dh,1,pop(curr,dl),pop(nxt,1),"one")
        two=rowcost(dl,dh,pop(prev,dl),pop(curr,2),pop(nxt,1),"two")
        mid=rowcost(dl,dh,pop(prev,2),pop(curr,2),pop(nxt,1),"mid")
        end=rowcost(dl,dh,pop(prev,2),pop(curr,1),0,"end")
        for t,mode in ((0,0),(1,0),(2,0),(4,0),(1,1),(2,1),(4,1),
                       (1,2),(2,2),(4,2),(16,2)):
            if not possible:
                break
            def cost(row):
                tr,ro,rs,valid=row
                R=(ro if mode==0 else rs if mode==2 else (ro+rs)//2)
                return np.where(valid,tr+t*R,INF)
            dp=cost(root)[0,:,:]
            dp=(dp[:,:,None]+cost(one)).min(axis=0)
            step2,step,finish=cost(two),cost(mid),cost(end)[:,:,0]
            kept=set()
            for D in range(2,2*M+1):
                val=int((dp+finish).min())
                for r in possible:
                    if r-2<=D<=2*r and (dl+2*D-2)*cfloor(dh)<F*r and val<F*(21+4*t*r)//4:
                        kept.add(r)
                if kept==possible:
                    break
                dp=(dp[:,:,None]+(step2 if D==2 else step)).min(axis=0)
            possible &= kept
        overall |= possible
        if possible:
            print("Delta bin",(dl,dh),"compatible radii",sorted(possible),flush=True)
    return overall

live=run()
print("Radii 5..23 not excluded by maximum-degree-root row bounds:",sorted(live))
print("Radii outside this computed range were not checked in this pass.")
```
