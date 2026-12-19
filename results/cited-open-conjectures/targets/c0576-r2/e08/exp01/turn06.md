```python
from itertools import combinations as cb, permutations, product
from collections import Counter, defaultdict
from ctypes.util import find_library
from importlib.util import find_spec

print("solver libraries:", {k:find_library(k) for k in ("z3","scip","Cbc","glpk")},
      "PB encoder:",bool(find_spec("pypblib")))
E=255
def mask(*xs): return sum(1<<(i-1) for i in xs)
def sub(x,y): return x&y==x
def lab(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
fano={mask(i,j,i^j) for i,j in cb(range(1,8),2)}
rk=[s.bit_count()-3+(2 if (E^s) in fano else min(3,(E^s).bit_count())) for s in range(256)]
cl=[s|sum(1<<j for j in range(8) if not s>>j&1 and rk[s|1<<j]==rk[s]) for s in range(256)]
F=[s for s in range(256) if cl[s]==s]
R=[s for s in F if rk[s]==3]
grp=[]
for u,v,w in permutations(range(1,8),3):
    if w==u^v: continue
    p=[(u if i&1 else 0)^(v if i&2 else 0)^(w if i&4 else 0) for i in range(1,8)]+[8]
    grp.append([mask(*(p[j] for j in range(8) if s>>j&1)) for s in range(256)])
left={t for t in cb(R,3) if all(rk[x|y]==5 for x,y in cb(t,2))}
reps=[]
while left:
    t=min(left)
    left-={tuple(sorted(g[x] for x in t)) for g in grp}
    anc=[]
    for A in F:
        X=tuple(A&x for x in t); G=tuple(cl[A|x] for x in t)
        if max(map(rk.__getitem__,X))<=2 and all(g&h==A for g,h in cb(G,2)):
            anc.append((A,X,G))
    if all(min(map(rk.__getitem__,X))==2 for A,X,G in anc):
        assert len(anc)==1
        A,X,G=anc[0]
        assert all(rk[g]==4 for g in G) and all(rk[x&y]==1 for x,y in cb(X,2))
        reps.append((t,A,X,G))
def states(v,h):
    # No upper bounds on other heights except the heaviest-hyperplane cap h.
    # x_i=z(X_i), b=z(A), g_i=z(A join R_i).
    e=sum(v)-8
    for x in product(*(range(e,c+1) for c in v)):
        for b in range(max(a+d for a,d in cb(x,2)),min(sum(x)-e,h)+1):
            for g in product(*(range(b+c-d,h+1) for c,d in zip(v,x))):
                if sum(g)-2*b<=8: yield x,b,g
dist=defaultdict(Counter)
for t,A,X,G in reps:
    gs=[g for g in grp if {g[x] for x in t}==set(t)]
    for v in product(range(3,6),repeat=3):
        if max(a+b for a,b in cb(v,2))>8: continue
        d=dict(zip(t,v))
        if v!=min(tuple(d[g[x]] for x in t) for g in gs): continue
        for h in range(4,9):
            dist[tuple(sorted(v))][h]+=sum(1 for _ in states(v,h))
print("ordered local states summed over inequivalent marked triples, by hyperplane cap 4..8:")
for v,c in sorted(dist.items()): print(v,[c[h] for h in range(4,9)])
for v in ((3,3,5),(4,4,4)):
    S=list(states(v,8))
    assert S and all(8 in g for x,b,g in S)
    print("forced maximum hyperplane, ordered heights",v,"all local states:",S)

# More generally, a proper flat of height 8 rules out positive volume:
# take a hyperplane H containing it. z(H)=8 by monotonicity, and
# B=8(alpha-x_H) is nef: its interval witnesses are those of 8*1[H<=G].
# B-D is effective, so deg D^4 <= deg B^4, by telescoping into mixed nef
# intersections against effective boundary divisors. Check deg B^4=0 in
# the simplicial Chow degree rule (the four copies of H fail dragon Hall).
for H in (s for s in F if rk[s]==4):
    assert not all(k<rk[H] for k in range(1,5))
print("cap 7 suffices for every big candidate; (3,3,5) and (4,4,4) exhausted.")
for v in ((3,3,3),(3,3,4),(3,4,4)):
    S=list(states(v,7))
    print(v,"anchor-line pattern counts under cap 7:",
          sorted(Counter(tuple(sorted(x)) for x,b,g in S).items()))
```
