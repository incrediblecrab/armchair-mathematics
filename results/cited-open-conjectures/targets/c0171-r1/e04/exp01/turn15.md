```python
from collections import Counter
from fractions import Fraction as Q
import networkx as nx
import numpy as np

# Test the finite obstruction from the witness reduction without choosing
# disjoint slabs. Keep ALL r levels and their nearest-neighbor constraints.
# As in turn 14, root the residual block at its longest arm. Put every
# arm vertex at the level of its attachment. Fold all levels >=r-1
# into the last level. For r>=3 all r levels are nonempty; every cut
# between consecutive levels has at least two edges (the block has no
# bridge), and each interior level has degree volume at least four.
#
# Let b_i be cut edge counts, V_i the degree volumes, z_i the fraction
# of volume staying in level i. Compress normalized adjacency to the
# orthonormal degree-square-root vectors of these r levels. The EXACT
# squared Frobenius norm of the compression is
#   E = sum z_i^2 + 2 sum (b_i/V_i)(b_i/V_(i+1)) <= T < 21/4.
# Also V_i=(b_(i-1)+b_i)/(1-z_i), and sum V_i=2m<4r^2.
# This uses neither a conjectured spectral bound nor a fitted constant.

def audit(G, level):
    r = 1 + max(level.values())
    V = [0]*r
    b = [0]*(r+1)
    for u in G:
        V[level[u]] += G.degree[u]
    for u,v in G.edges():
        i,j = sorted((level[u],level[v]))
        assert j-i <= 1
        if j>i:
            b[j] += 1
    z = [1-Q(b[i]+b[i+1],V[i]) for i in range(r)]
    E = sum(t*t for t in z)+2*sum(Q(b[i]*b[i],V[i-1]*V[i]) for i in range(1,r))
    T = sum(Q(2,G.degree[u]*G.degree[v]) for u,v in G.edges())
    assert E<=T and sum(V)==2*G.number_of_edges() and min(b[1:-1])>=2
    return E,T

for k in (3,6,9,16):
    B=nx.circular_ladder_graph(2*k)
    G=B.copy()
    level=nx.single_source_shortest_path_length(B,0)
    for i in B:
        if i%4==0:
            nx.add_path(G,[i,("tip",i)])
            level["tip",i]=level[i]
    r=nx.radius(G)
    lev={v:min(i,r-1) for v,i in level.items()}
    e,t=audit(G,lev)
    print("Exact compression audit, base order",len(B),"r",r,"E",e,"T",t)

# Integer lower-bound DP. F is the denominator of transition probabilities.
# Bin z by [j/Z,(j+1)/Z]; bin positive cut counts by [lo,hi]. Store
# LOWER endpoints of transition fractions and diagonal costs. Multiply
# E by F^2 so the entire shortest-path calculation is integer. Add w
# times a LOWER bound on the total volume; w>=0 is a dual multiplier.
# Any true counterexample therefore needs optimum < (21/4) F^2+4wr^2.
F,Z=192,24
assert F%Z==0
INF=10**14
S=F+1

def relax(M, weights):
    # This pass assumes r<=M, so a cut has at most 2M^2-1 edges.
    lo,hi=[],[]
    x=2
    while x<=2*M*M-1:
        y=min(2*M*M-1,x+x//5)
        lo.append(x)
        hi.append(y)
        x=y+1
    L=np.array(lo,dtype=np.int64)
    H=np.array(hi,dtype=np.int64)
    B=len(L)
    j=np.arange(Z,dtype=np.int64)
    # Interior row with incoming bin a, outgoing bin b and loop bin j.
    A=L[:,None,None]
    B0=L[None,:,None]
    left=F*(Z-j-1)*A//(Z*(A+H[None,:,None]))
    right=F*(Z-j-1)*B0//(Z*(B0+H[:,None,None]))
    vol=np.maximum(4,((A+B0)*Z+Z-j-1)//(Z-j))
    diag=(F*j//Z)**2
    # Row with a missing incoming or outgoing cut.
    endprob=F*(Z-j-1)//Z
    endvol=np.maximum(2,(L[:,None]*Z+Z-j-1)//(Z-j))
    # min_q( cost[b,q] + 2*q*y ) closes the previously pending cut.
    levels=np.arange(S,dtype=np.int64)
    cross=2*levels[:,None]*levels[None,:]
    bins=np.arange(B,dtype=np.int64)
    state=(bins[None,:,None]*S+right).ravel()
    start=(bins[:,None]*S+endprob).ravel()
    survivors=set(range(3,M+1))
    certificates={}
    for w in weights:
        row=diag+w*vol
        end=diag+w*endvol
        dp=np.full(B*S,INF,dtype=np.int64)
        np.minimum.at(dp,start,end.ravel())
        for height in range(2,M+1):
            close=(dp.reshape(B,S,1)+cross[None,:,:]).min(axis=1)
            lower=int((close[:,endprob]+end).min())
            upper=21*F*F//4+4*w*height*height
            if height>=3 and lower>=upper:
                survivors.discard(height)
                certificates.setdefault(height,(w,lower,upper))
            if height<M:
                nxt=(close[bins[:,None,None],left]+row).ravel()
                dp.fill(INF)
                np.minimum.at(dp,state,nxt)
    print("Prior bound",M,"cut bins",B,"remaining radii",sorted(survivors),
          flush=True)
    for h in sorted({max(survivors,default=2)+1,M} & certificates.keys()):
        print("  excluded r",h,"(volume multiplier, integer lower, strict upper)",
              certificates[h],flush=True)
    return survivors

old=116
live=set(range(3,old+1))-{112}
for _ in range(4):
    live &= relax(old,(0,1,4,12))
    new=max(live,default=2)
    if new==old:
        break
    old=new
print("Smallest-counterexample necessary bounds from simultaneous level compression:",
      "r <=",new,"n <=",new*new,"m <=",2*new*new-1,
      "(not an enumeration of graphs within these bounds).")
```
