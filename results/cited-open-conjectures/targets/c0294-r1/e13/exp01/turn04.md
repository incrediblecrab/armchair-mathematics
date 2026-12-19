```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from fractions import Fraction
from math import comb

# If a small end cycle A is rainbow, index its vertices cyclically modulo t.
# Label y in another factor cycle D by i when y -> A[i] is backward.
# Goodness forces class(succ(y)) = class(A[i-1]), so y has at most one label.
# For active labels i != j, inserting the two complementary segments of A
# after vertices y,w of D labeled i,j would merge A,D unless
# succ(y) -> A[j-1] or succ(w) -> A[i-1]. This holds for EVERY such y,w.
# Thus either every i has successor label j-1 or every j has successor label i-1.
def rainbow_check(t):
    counts = Counter()
    for b in range(1,t+1):
        for I in combinations(range(t),b):
            for vals in product((-1,)+I, repeat=b):
                # -1 means no common active successor label in that bucket.
                f = dict(zip(I,vals))
                if any(f[i] != (j-1)%t and f[j] != (i-1)%t
                       for i,j in combinations(I,2)):
                    continue
                forced_cycle = set()
                for i in I:
                    path = []
                    while i != -1 and i not in path:
                        path.append(i)
                        i = f[i]
                    if i != -1:
                        forced_cycle.update(path[path.index(i):])
                if forced_cycle:
                    # Following successors around the single cycle D never
                    # escapes this label cycle. Every active label must be on it.
                    u = min(forced_cycle)
                    orbit = {u}
                    v = f[u]
                    while v != u:
                        orbit.add(v)
                        v = f[v]
                    if orbit != set(I):
                        continue
                if b >= 2:
                    assert forced_cycle == set(I) and b <= 3
                counts[b,bool(forced_cycle)] += 1
    return dict(counts)

for t in (3,4,5):
    print("rainbow length",t,"possible label-map summaries:",rainbow_check(t))

# If |D|>12, a forced label cycle using <=3 labels cannot cover D:
# the successors are in <=3 classes of which A already used one vertex each.
# Consequently at most one label is active and D contributes <=4 backward arcs.
W = (0,1,2,3,6,9,12,15,18,21,50)
def eqcost(n,s):
    q,r = divmod(s,n)
    return (n-r)*W[q] + (r*W[q+1] if r else 0)

def compositions(n):
    if n==0:
        yield ()
    for i in range(3,n+1):
        for tail in compositions(n-i):
            yield (i,)+tail

P = {}
for a in combinations_with_replacement(range(6),5):
    t = sum(a)
    if 3<=t<=22 and 2*max(a)<=t and 2*(5-min(a))<=25-t:
        P.setdefault(t,[]).append(a)

from functools import lru_cache
@lru_cache(None)
def cut(left,right):
    t=sum(left)
    local=[]
    both=[]
    for a in P[t]:
        M=sum(x*(5-x) for x in a)
        b=M
        if len(left)==1 and max(a)==1:
            b=min(b,sum(4 if d>12 else d for d in right))
        E=t*(25-t)-M
        assert E%2==0
        s=max(0,E//2-b)
        local.append(eqcost(t,s))
        both.append(eqcost(t,s)+eqcost(25-t,s))
    return min(local),min(both)

by_q={}
for L in compositions(25):
    q=len(L)
    if q<2: continue
    best=0
    for j in range(1,q):
        A,D=L[:j],L[j:]
        # Reversing all arcs lets either side be the first side.
        best=max(best,cut(A,D)[1],cut(D,A)[1])
    # Disjoint ends pay separately even when neither cut alone is enough.
    best=max(best,cut(L[:1],L[1:])[0]+cut(L[-1:],L[:-1])[0])
    by_q.setdefault(q,Counter())[best]+=1
    assert best>=60,(L,best)
for q,dist in sorted(by_q.items()):
    print("factor cycles",q,"ordered length types",sum(dist.values()),
          "worst certified charge",min(dist),"number at worst",dist[min(dist)])
mu=Fraction(25*sum(comb(20,b)*W[abs(b-10)] for b in range(21)),60*2**20)
assert mu==Fraction(2759215,3145728)
print("conditional on end-cut ordering: minimum >=60; normalized mean",mu,
      "Hamiltonian fraction >=",1-mu)
```
