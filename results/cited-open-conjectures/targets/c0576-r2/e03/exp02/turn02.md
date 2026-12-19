```python
from itertools import combinations
from functools import reduce, lru_cache
from operator import xor
from math import comb
from fractions import Fraction
from collections import Counter
import networkx as nx

# Drop orbit symmetry, keeping the very same matroid and allowed heights.
E = 255
def primal(s):
    if s.bit_count() != 3:
        return min(3,s.bit_count())
    return 3 if s&128 or reduce(xor,(i+1 for i in range(7) if s>>i&1)) else 2
rk = [s.bit_count()-3+primal(E^s) for s in range(256)]
fl = [[s for s in range(256) if rk[s]==j and all(rk[s|1<<i]>j for i in range(8) if not s>>i&1)] for j in range(6)]
Hs, Rs = fl[4], fl[3]
assert all(s.bit_count()==rk[s] for s in sum(fl[:4],[]))
G=nx.Graph()
G.add_nodes_from(Hs)
G.add_edges_from((s,t) for s,t in combinations(Hs,2) if rk[s&t]==3)
cliques=list(nx.find_cliques(G))
print("maximal hyperplane cliques by size",sorted(Counter(map(len,cliques)).items()))
subs={tuple(sorted(q)) for p in cliques for n in range(1,len(p)+1) for q in combinations(p,n)}
subs=sorted(subs,key=lambda s:-len(s))
print("number of nonempty cliques",len(subs))

# For A of rank <=2, all individual masses in [A,E] are nonnegative:
# A+i is a flat and z(A+i)>=0=z(A).
# Thus |S|h <= a max_{i outside A} #{H in S:i in H}
# for any family S of height-h hyperplanes containing A.
# Store local density and the [R,E] count for each clique.
def costs(S):
    density=Fraction(1)
    for A in sum(fl[:3],[]):
        q=[t for t in S if t&A==A]
        if len(q)<2: continue
        load=max(sum(t>>i&1 for t in q) for i in range(8) if not A>>i&1)
        density=max(density,Fraction(len(q),load))
    atR=max(sum(t&r==r for t in S) for r in Rs)
    return density,atR
cost={s:costs(s) for s in subs}

def C(b): return comb(b,4)
def moment(b): return b**3*max(0,b-2)

# Three choices of an element, at the intervals [A,E] with |A|=0,1,2.
# Normalize each mass vector by a. For each H the probability the three
# chosen elements all lie in H is at least (b_H/a)^3. At the resulting
# triple R, sum_{H>=R}(b_H-2)_+ <= a-2 by [R,E] and b_H>=c_R.
# Hence sum moment(b_H) <= a^3(a-2).
@lru_cache(None)
def group_bound(n,g,h):
    if n==0: return 0
    return max(C(b)+group_bound(n-1,g-max(0,b-2),h)
               for b in range(min(h,g+2)+1))

for a in range(6,11):
    print("a =",a,"threshold",C(a-1))
    for h in range(4,a):
        g=a-h
        if 2*h>a:
            cap=next(len(s) for s in subs if cost[s][0]*h<=a
                     and cost[s][1]*(h-2)<=a-2)
        else:
            cap=len(Hs)
        ratio=Fraction(C(h-1),moment(h-1)) if h>=5 else Fraction(0)
        mm=a**3*(a-2)
        # Knapsack relaxation: every height < h earns at most ratio per unit.
        lm=max(n*C(h)+int((mm-n*moment(h))*ratio)
               for n in range(1,min(cap,mm//moment(h))+1))
        # Fix T of weight h. Groups of neighbors meeting T in R have
        # sum (b_K-2)_+ <= g; nonneighbors have b_K <= g by [T & K,E].
        lt=[]
        for T in Hs:
            widths=[sum(t!=T and (t&T)==r for t in Hs) for r in Rs if r&T==r]
            lt.append(C(h)+(len(Hs)-1-sum(widths))*C(min(g,h))
                      +sum(group_bound(n,g,h) for n in widths))
        bound=min(lm,max(lt),len(Hs)*C(h))
        print(" h, heavy-count cap, moment/neighbor/combined score ceilings:",
              h,cap,lm,max(lt),bound,"OPEN" if bound>C(a-1) else "excluded")
```


