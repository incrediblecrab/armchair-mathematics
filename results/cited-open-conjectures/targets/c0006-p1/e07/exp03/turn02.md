```python
from itertools import combinations, pairwise
from functools import lru_cache
from bisect import bisect_right
from collections import Counter
import networkx as nx

seed = 0x67cc183e1f07ecfd8fd84fff3ffa7ff3ff81ffc04ffe0
red20 = {e for i, e in enumerate(combinations(range(20), 2)) if seed >> i & 1}
pending = {(1,3), (1,4), (1,5), (6,4), (7,4), (7,5)}

def window(n, start):
    return frozenset((a,b) for a,b in combinations(range(n),2)
                     if (a+start,b+start) in red20)

def path(t):
    p = [t[i//2] if i % 2 == 0 else t[-1-i//2] for i in range(8)]
    return [tuple(sorted(e)) for e in pairwise(p)]

# Project every AP8 using precisely s vertices on the small side onto its
# crossing edges. For s <= 2 it needs no edges internal to the small side.
def blue_clauses(n, red, before, s):
    small = tuple(range(-s,0)) if before else tuple(range(n,n+s))
    clauses = set()
    for big in combinations(range(n),8-s):
        edges = path(small+big if before else big+small)
        if any(e in red for e in edges):
            continue
        masks = [0]*s
        for a,b in edges:
            if a in small or b in small:
                x,y = (a,b) if a in small else (b,a)
                assert 0 <= y < n
                masks[small.index(x)] |= 1 << y
        assert all(masks)
        clauses.add(tuple(masks))
    return sorted(clauses)

def two_steps(n, red):
    return {(a,c) for a,b,c in combinations(range(n),3)
            if (a,b) in red and (b,c) in red}

@lru_cache(None)
def projection(n, red, before):
    bad = [(1<<a)|(1<<b) for a,b in two_steps(n,red)]
    single = [a for a, in blue_clauses(n,red,before,1)]
    pairs = blue_clauses(n,red,before,2)
    dom = sorted((m for m in range(1<<n)
                  if all(m&b != b for b in bad) and all(m&a for a in single)),
                 key=lambda m:(m.bit_count(),m))
    sizes = [m.bit_count() for m in dom]
    full = (1<<len(dom))-1
    ones = [sum(1<<i for i,m in enumerate(dom) if m>>v&1) for v in range(n)]
    pred = [sum(1<<a for a in range(b) if (a,b) in red) for b in range(n)]

    @lru_cache(None)
    def hits(m):
        if not m:
            return 0
        low = m & -m
        return ones[low.bit_length()-1] | hits(m-low)

    pair_filters = [(a,hits(b)) for a,b in pairs]

    @lru_cache(None)
    def compatible(m, adjacent, step):
        # If both small vertices meet a common big vertex in red, a red
        # two-step between them closes an MC4. A red edge between them instead
        # forbids an inversion along any red big-side edge (the 2+2 split).
        forbidden = m if step else 0
        if adjacent:
            for v in range(n):
                if m>>v&1:
                    forbidden |= pred[v]
        ok = full ^ hits(forbidden)
        for a, allowed in pair_filters:
            if not (a&m):
                ok &= allowed
                if not ok:
                    break
        return ok

    @lru_cache(None)
    def pair_max(cap1,cap2,adjacent,step):
        i1,i2 = bisect_right(sizes,cap1), bisect_right(sizes,cap2)
        if not i1 or not i2:
            return -1
        eligible = (1<<i2)-1
        best = -1
        for i in range(i1-1,-1,-1):
            if sizes[i]+sizes[i2-1] <= best:
                break
            ok = eligible & compatible(dom[i],adjacent,step)
            if ok:
                best = max(best,sizes[i]+sizes[ok.bit_length()-1])
        return best

    def single_max(cap):
        i = bisect_right(sizes,cap)
        return sizes[i-1] if i else -1

    return single_max,pair_max

def side_bound(n, red, m, small_red, before, need_pairs):
    single_max,pair_max = projection(n,red,before)
    caps = [14-sum(v in e for e in small_red) for v in range(m)]
    singles = [single_max(c) for c in caps]
    if min(singles)<0:
        return None,None
    u = sum(singles)
    if not need_pairs:
        return u,u
    steps = two_steps(m,small_red)
    G = nx.Graph()
    for x,y in combinations(range(m),2):
        mx = pair_max(caps[x],caps[y],(x,y) in small_red,(x,y) in steps)
        if mx<0:
            return u,None
        loss = singles[x]+singles[y]-mx
        assert loss>=0
        if loss:
            G.add_edge(x,y,weight=loss)
    matching = nx.max_weight_matching(G)
    assert len({v for e in matching for v in e}) == 2*len(matching)
    return u,u-sum(G[a][b]["weight"] for a,b in matching)

def total(fixed,*caps):
    return None if None in caps else fixed+min(caps)

def rejects(x):
    return x is None or x<171

stats = Counter()
remaining = []
table = []
for i in range(9):
    L = window(12,i)
    row = []
    for j in range(8):
        R = window(13,j)
        f = len(L)+len(R)
        su = side_bound(13,R,12,L,True,False)[0]
        sv = side_bound(12,L,13,R,False,False)[0]
        singly = total(f,su,sv)
        bound = singly
        if rejects(singly):
            stats["single"] += 1
        else:
            pu = side_bound(13,R,12,L,True,True)[1]
            pv = side_bound(12,L,13,R,False,True)[1]
            bound = total(f,pu,pv)
            if rejects(bound):
                stats["pair"] += 1
            else:
                stats["survive"] += 1
                remaining.append((i+1,j+1,bound))
        if (i+1,j+1) in pending:
            print("Previously unresolved:",(i+1,j+1),"fixed",f,
                  "row/col single crossing bounds",su,sv,
                  "final total upper",bound,flush=True)
        row.append("-" if bound is None else str(bound))
    table.append(row)
print("Total-red upper bounds; '-' means a local domain is empty:")
for row in table:
    print(" ".join(row))
print("Exclusions by single-line or disjoint line-pair projections:",dict(stats))
print("Survivors of these bounds:",remaining)
print("Still unresolved after both runs:",[p for p in remaining if p[:2] in pending])
```
