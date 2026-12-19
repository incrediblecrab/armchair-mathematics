```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

# A red pair has at most 12 common red neighbours: its common red
# neighbourhood is triangle-free, with red maximum degree <=5 (no blue
# K6). On 13 vertices its <=32 red edges contradict the density floor 36.
# For an edge ab in any triangle-free side W, W contains exactly
# |W|-d_W(a)-d_W(b) common BLUE neighbours of a,b. If a,b have global
# deficits i,j from 17, their global common-red count is 9-i-j+h,
# where h is their common-blue count.
rep12 = [0x55295ebbc1a0570, 0x55295ebbc1e0570, 0x55295ebbc1e0470,
         0x24c607cfae1c01f0, 0x5aa8aaafc156780]
def unpack(n,m):
    return [p for j,p in enumerate(combinations(range(n),2)) if (m>>j)&1]

def allocations(n,budget):
    yield (0,)*n
    for t in range(1,budget+1):
        for q in combinations_with_replacement(range(n),t):
            ds=[0]*n
            for v in q:
                ds[v]+=1
            yield tuple(ds)

for m in rep12:
    E=unpack(12,m)
    d=[sum(v in p for p in E) for v in range(12)]
    counts=Counter()
    for D in allocations(12,5):
        if any(d[v]+D[v]<4 for v in range(12)):
            continue
        if any(d[a]+d[b]+D[a]+D[b]<9 for a,b in E):
            continue
        counts[sum(D)]+=1
    print("12-side",hex(m),"degrees", sorted(d),"possible local deficits",sorted(counts.items()),flush=True)

# Compute every ordered 11-side with ALL vertices regular, conditional on
# cap C on common-blue counts of adjacent regular vertices. This is a
# necessary-condition enumeration, NOT a presumption that C=2 holds.
# Enumerate by exact side degrees 3..5 and enforce d(a)+d(b)>=11-C.
def regular_sides(n,C):
    P=list(combinations(range(n),2))
    edge={p:i+1 for i,p in enumerate(P)}
    base=[[-edge[a,b],-edge[a,c],-edge[b,c]] for a,b,c in combinations(range(n),3)]
    base.extend([edge[a,f],edge[b,f],edge[b,e],edge[c,e],edge[c,d]]
                for a,b,c,d,e,f in combinations(range(n),6))
    pool=IDPool(start_from=len(P)+1)
    at={}
    for v in range(n):
        D=[edge[p] for p in P if v in p]
        base.extend(CardEnc.atleast(D,bound=n-8,vpool=pool).clauses)
        base.extend(CardEnc.atmost(D,bound=5,vpool=pool).clauses)
        for j in range(n-8,6):
            at[v,j]=pool.id()
            base.extend([-at[v,j]]+q for q in CardEnc.atleast(D,bound=j,vpool=pool).clauses)
    for a,b in P:
        for i in range(n-8,6):
            j=n-C-i
            if j<=n-8:
                continue
            base.append([-edge[a,b]]+([at[a,i+1]] if i<5 else [])+([at[b,j]] if j<=5 else []))
    counts=Counter()
    rooted=Counter()
    masks=[]
    with Solver(name="g4",bootstrap_with=base) as s:
        while s.solve():
            pos=set(i for i in s.get_model() if 1<=i<=len(P))
            E=[p for p in P if edge[p] in pos]
            d=[sum(v in p for p in E) for v in range(n)]
            assert all(n-8<=t<=5 for t in d)
            assert all(d[a]+d[b]>=n-C for a,b in E)
            counts[tuple(sorted(Counter(d).items()))]+=1
            for a,b in E:
                rooted[tuple(sorted((d[a]-1,d[b]-1)))+(n-d[a]-d[b],)]+=1
            masks.append(sum(1<<(i-1) for i in pos))
            s.add_clause([-i if i in pos else i for i in range(1,len(P)+1)])
    print("all-regular ordered sides",n,"cap",C,"count",len(masks),
          "degree histograms",sorted(counts.items()),"rooted singleton/double sizes", sorted(rooted.items()),flush=True)
    return masks

# Cap 2 is derived for 212 if every 12-side in the first test requires
# at least two deficits. Cap 3 needs no such test.
strong=regular_sides(11,2)
weak=regular_sides(11,3)
```
