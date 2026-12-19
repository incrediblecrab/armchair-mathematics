```python
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
import numpy as np
import networkx as nx

# Couple the two budgets from the witness reduction instead of bounding
# T(B) and R(B) independently. Let B be the residual block, J the graph
# after peeling the tips, and alpha=R(G)-R(J). We have
#   T(G)<(21/4)alpha,  alpha<1,  R(J)+alpha<r.
# Therefore for EVERY integer 0<=t<=21,
#   4T(B)+tR(B) < 21+t(r-1)-4[T(G)-T(B)]-t[R(J)-R(B)].
# Each first leaf increases T by at least 1/(Delta(B)+1), because its
# parent's previous neighbors all have degree >=2. If the deepest
# level from a maximum-degree root is D=r-2, a length-two arm is
# necessary. Extending its first leaf increases T by >=2/3, and
# J still contains one leaf, whose R gain is >=1/(2 sqrt(Delta+1)).

# Work with actual *populations*, not volumes. If consecutive level
# populations are a,b,c,d,e, the center level's degrees are at most
# b+c+d-1, and its neighbors' degrees at most
# max(a+b+c,b+c+d,c+d+e)-1. These bounds use simplicity.
# Allocate 4T+tR to the vertices: an incidence from degree x to y
# gets (8+t sqrt(xy))/(x(x+y)). Adding both orientations recovers
# exactly the full edge contribution. Thus a vertex pays at least
# min (8+t sqrt(xy))/(x+y) over the possible endpoint degrees.
# This minimum is at a corner: for fixed x, the derivative in y
# has numerator t sqrt(x)(x-y)/(2 sqrt(y))-8, which is decreasing.
F = 4096
INF = 10**12
def floorcost(x,y,t):
    return (8*F+t*isqrt(F*F*x*y))//(x+y)

for B in (nx.cycle_graph(14),nx.circular_ladder_graph(12),nx.grid_2d_graph(4,8)):
    root=max(B,key=B.degree.__getitem__)
    dist=dict(nx.single_source_shortest_path_length(B,root))
    D=max(dist.values())
    A=[sum(k==j for k in dist.values()) for j in range(D+1)]
    dv=max(dict(B.degree()).values())
    T=sum(Q(2,B.degree[u]*B.degree[v]) for u,v in B.edges())
    RF=sum(isqrt(F*F//(B.degree[u]*B.degree[v])) for u,v in B.edges())
    for t in (0,7,21):
        z=[0,0]+A+[0,0]
        lower=0
        for i,k in enumerate(A):
            a,b,c,d,e=z[i:i+5]
            X=min(dv,b+c+d-1)
            Y=min(dv,max(a+b+c,b+c+d,c+d+e)-1)
            lower+=k*min(floorcost(x,y,t) for x in (2,X) for y in (2,Y))
        assert lower <= 4*F*T+t*(RF+B.number_of_edges())
    print("Population row audit: depth",D,"populations",A,"T",T)

# Exact integer shortest-path relaxation on successive four-level
# windows. Positive population bins have inclusive endpoints; we use
# their lower endpoints for counts and their upper endpoints for degree
# caps. Zero is reserved for absent levels. Only the last real level
# may be a singleton, apart from the root.
intervals=[(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,7),(8,11),
           (12,17),(18,26),(27,40),(41,60),(61,95),(96,150)]
dbins=[(2,2),(3,3),(4,4),(5,5),(6,7),(8,9),(10,11),(12,14),
       (15,17),(18,21),(22,25),(26,30),(31,36),(37,43),
       (44,51),(52,60)]
M=23
def solve(dl,dh):
    # R(B)>=|B|sqrt(2 Delta)/(Delta+2). The a-priori radius range
    # and Delta<=60 are from turn 17 (only radii >=5 used here).
    coef=isqrt(2*dh*F*F//(2+dh)**2)
    popmax=(F*M-1)//coef
    assert popmax<=intervals[-1][1]
    bins=[(l,min(h,popmax)) for l,h in intervals if l<=popmax]
    low=np.array([l for l,h in bins],dtype=np.int64)
    high=np.array([h for l,h in bins],dtype=np.int64)
    K=len(bins)
    a,b,c,d,e=np.ix_(high,high,high,high,high)
    X=np.clip(b+c+d-1,2,dh)
    Y=np.clip(np.maximum(np.maximum(a+b+c,b+c+d),c+d+e)-1,2,dh)
    live={r for r in range(5,M+1) if dl+2*(r-2)-2<=((r*F-1)//coef)}
    for t in (0,4,10,16,21):
        if not live:
            break
        table=np.zeros((dh+1,dh+1),dtype=np.int64)
        for x in range(2,dh+1):
            for y in range(2,dh+1):
                table[x,y]=min(floorcost(i,j,t) for i in (2,x) for j in (2,y))
        row=low[None,None,:,None,None]*table[X,Y]
        # Initial prefix (absent,absent,root,first level).
        dp=np.full((K,K,K,K),INF,dtype=np.int64)
        dp[0,0,1,(low<=dh)&(high>=dl)]=0
        kept=set()
        for D in range(2,2*max(live)+1):
            # Extend by a positive level, paying the middle row.
            nxt=(dp[:,:,:,:,None]+row).min(axis=0)
            nxt[:,:,:,0]=INF
            if D>=3:
                # Close by two absent levels to charge rows D-1 and D.
                one=(nxt+row[:,:,:,:,0]).min(axis=0)
                val=int((one+row[:,:,:,0,0]).min())
                for r in live:
                    if not r-2<=D<=2*r:
                        continue
                    if (dl+2*D-2)*coef>=F*r:
                        continue
                    extra=4*F//(dh+1)
                    if D==r-2:
                        extra+=8*F//3 + t*isqrt(F*F//(dh+1))//2
                    if val<(21+t*(r-1))*F-extra:
                        kept.add(r)
            if kept==live:
                break
            nxt[:,:,:,1]=INF
            dp=nxt
        live &= kept
    return live

all_live=set()
for dl,dh in dbins:
    live=solve(dl,dh)
    all_live |= live
    if live:
        print("Delta bin",(dl,dh),"compatible radii",sorted(live),flush=True)
print("Radii 5..23 not excluded by the coupled population calculation:",sorted(all_live))
print("These are relaxed necessary conditions, not candidate graphs.")
```
