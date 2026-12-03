```python
from itertools import product, combinations
from collections import Counter
import numpy as np
import networkx as nx

# Four independent full tips e4,...,e7, six full core sites F in F5^3,
# and six triple sites R in F5^3 shifted together by e4+e5+e6+e7.
# A 5-sum cannot mix R and the full sites. In the 20-full/10-residual
# construction every tip must contribute zero, so its partner contributes 4.
# The possible residual targets are exactly the secant lines of A=sum(F)-F.
# Conversely any six distinct A summing to zero can be realized by F=-A.
V = np.array(list(product(range(5), repeat=3)), dtype=np.int16)
weights = np.array([25,5,1], dtype=np.int16)
ids = lambda x: (x % 5) @ weights
origin, e1, e2, e3 = 0,25,5,1
base = [origin,e1,e2,e3]
others = sorted(set(range(125))-set(base))
lines = sorted({tuple(sorted(ids(V[i]+np.arange(5)[:,None]*(V[j]-V[i])).tolist()))
                for i,j in combinations(range(125),2)})
lines = np.array(lines)
def coef(n,c):
    return np.array([x for x in product(range(c+1),repeat=6) if sum(x)==n],
                    dtype=np.int16)
C5,C10 = coef(5,3),coef(10,3)
allpairs = np.array(list(combinations(others,2)))
hist, linehist = Counter(), Counter()
full_masks = {}
survivors = []
for k in range(0,len(allpairs),64):
    pairs = allpairs[k:k+64]
    R = np.column_stack((np.tile(base,(len(pairs),1)),pairs))
    ss5 = ids(C5 @ V[R])
    good = ~(ss5==0).any(axis=1)
    if not good.any(): continue
    R = R[good]
    ss10 = ids(C10 @ V[R])
    for r,sums in zip(R,ss10):
        hit = np.zeros(125,dtype=bool)
        hit[sums]=True
        nh=125-int(hit.sum())
        hist[nh]+=1
        if nh<6:
            linehist[0]+=1
            continue
        L=lines[~hit[lines].any(axis=1)]
        linehist[len(L)]+=1
        if len(L)<6: continue
        g=nx.Graph()
        for row in L.tolist():
            g.add_edges_from(combinations(row,2))
        for cl in nx.find_cliques(g):
            if len(cl)<6:continue
            for A in combinations(sorted(cl),6):
                if (V[list(A)].sum(axis=0)%5).any():continue
                if A not in full_masks:
                    # For distinct sites, a 5-sum never uses four copies
                    # of one site and a single copy of a different site.
                    full_masks[A]=not (ids(C5 @ V[list(A)])==0).any()
                if full_masks[A]:
                    survivors.append((r.tolist(),A))
                    break
            if survivors and survivors[-1][0]==r.tolist(): break
print("Normalized unordered final two sites, rank-three residual; enumerated",len(allpairs))
print("N5-free residual placements by number of missed targets:",sorted(hist.items()))
print("Number of complete lines among holes:",sorted(linehist.items()))
print("Four-tip lifts defeating all pairings:",len(survivors),survivors[:3])

# Also test the sharp five-tip obstruction without the N5-free condition.
# Base plane: R = full horizontal line plus (0,1); all multiplicities 3.
# The five full points below have y-coordinates summing to 4 mod 5.
from math import comb
from collections import defaultdict
R2=[(i,0) for i in range(5)]+[(0,1)]
F2=[(1,1),(2,1),(3,1),(0,2),(0,4)]
assert len(set(R2+F2))==11 and sum(y for x,y in F2)%5==4
def indexed_plane(sites,caps):
    dp={(0,0,0):1}
    for (x,y),c in zip(sites,caps):
        nxt=defaultdict(int)
        for (l,a,b),v in dp.items():
            for t in range(c+1):
                nxt[l+t,(a+t*x)%5,(b+t*y)%5]+=v*comb(c,t)
        dp=nxt
    return dp
dp=indexed_plane(F2+R2,[4]*5+[3]*6)
# The five independent full tips in the other five dimensions cannot
# participate in any zero-sum, so the plane DP counts the original sequence.
print("Five-tip control (not screened for N5):", "N5",dp[5,0,0],"N30",dp[30,0,0],
      "pair target",tuple(sum(p[i] for p in F2)%5 for i in (0,1)),
      "attainable?", bool(indexed_plane(R2,[3]*6).get(
          (10,*(sum(p[i] for p in F2)%5 for i in (0,1))),0)))
```
