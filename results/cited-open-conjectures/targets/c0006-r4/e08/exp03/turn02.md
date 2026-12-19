```python
from itertools import combinations
from functools import lru_cache
from collections import Counter

M = 0x154e3c507c7f0fc1fe1ff0ffc3ff87ff87ffc3fff8fffc1fffe1ffff05ffffd7ffff7fffe82ffffe3ffff40
G = [[0]*27 for _ in range(27)]
for k,(i,j) in enumerate(combinations(range(27),2)):
    G[i][j] = G[j][i] = (M >> k) & 1

walk = (0,6,1,5,2,4,3)
ap = tuple(zip(walk,walk[1:]))
mc = ((0,1),(1,2),(2,3),(3,4),(4,5),(5,0))
L = 16

@lru_cache(None)
def paths(start,n,s):
    out = {}
    for t in combinations(range(n),s):
        if all(G[start+i][start+j] for i,j in zip(t,t[1:])):
            out.setdefault((t[0],t[-1]),t)
    return out

@lru_cache(None)
def projections(start,n,s,left):
    ranks = tuple(range(s) if left else range(s,7))
    internal = [(ranks.index(i),ranks.index(j)) for i,j in ap if i in ranks and j in ranks]
    exposed = sorted({ranks.index(i) for i in ranks for a,b in ap if
                      (a in ranks) != (b in ranks) and i in (a,b)})
    out = {}
    for t in combinations(range(n),len(ranks)):
        if all(not G[start+t[i]][start+t[j]] for i,j in internal):
            out.setdefault(tuple(t[i] for i in exposed),t)
    return tuple(out.values())

def blue(x,y,r,s):
    cross = [(min(a,b),max(a,b)-s) for a,b in ap if min(a,b)<s<=max(a,b)]
    for p in projections(x,L,s,True):
        for q in projections(y,r,s,False):
            c = tuple(1+r*p[i]+q[j] for i,j in cross)
            yield c, p+tuple(L+j for j in q)

def cycles(x,y,r):
    out = {}
    for s in range(1,6):
        for (a,b),p in paths(x,L,s).items():
            for (c,d),q in paths(y,r,6-s).items():
                clause = tuple(sorted((-1-r*a-d,-1-r*b-c)))
                if clause not in out:
                    out[clause] = p+tuple(L+j for j in q)
    return list(out.items())

def check(x,y,r,proof):
    # Rebuild each reason directly from its ordered vertex tuple; zero denotes contradiction.
    true = set()
    for consequence,t in proof:
        assert tuple(sorted(set(t))) == t and all(0<=i<L+r for i in t)
        isblue = len(t)==7
        clause = set()
        for a,b in (ap if isblue else mc):
            i,j = sorted((t[a],t[b]))
            if i<L<=j:
                v = 1+r*i+j-L
                clause.add(v if isblue else -v)
            else:
                start = x if j<L else y-L
                assert G[start+i][start+j] == (not isblue)
        remaining = {v for v in clause if -v not in true}
        assert remaining == ({consequence} if consequence else set())
        assert not clause & true
        if consequence:
            true.add(consequence)
    assert proof[-1][0]==0

def propagate(rows):
    reason = {}
    while True:
        before = len(reason)
        for c,t in rows:
            if any(v in reason for v in c):
                continue
            rem = [v for v in c if -v not in reason]
            if len(rem)>1:
                continue
            if rem:
                reason[rem[0]] = (c,t)
                continue
            proof,seen = [],set()
            def visit(v,c,t):
                if v in seen:
                    return
                for w in c:
                    if w != v:
                        visit(-w,*reason[-w])
                seen.add(v)
                proof.append((v,t))
            visit(0,c,t)
            return proof
        if before==len(reason):
            return None

def test(x,y,r):
    rows = list(blue(x,y,r,1)) + cycles(x,y,r)
    for width,s in [(1,None),(2,6),(3,2)]:
        if s is not None:
            rows.extend(blue(x,y,r,s))
        proof = propagate(rows)
        if proof is not None:
            check(x,y,r,proof)
            return width,proof
    return None

def display(r,proof):
    for v,t in proof:
        e = None if not v else (1+(abs(v)-1)//r, L+1+(abs(v)-1)%r)
        print("AP7" if len(t)==7 else "MC6",tuple(i+1 for i in t),
              "=>", ("red",e) if v>0 else ("blue",e) if v<0 else "contradiction")

excluded = set()
for r in (16,17):
    stats = Counter()
    unresolved = []
    best = None
    for x in range(12):
        for y in range(28-r):
            if r==17 and any((x,z) in excluded for z in (y,y+1)):
                stats["excluded by a 16+16 restriction"] += 1
                continue
            result = test(x,y,r)
            if result is None:
                unresolved.append((x+1,y+1))
                continue
            width,proof = result
            stats[f"checked tuple proof, max blue width {width}"] += 1
            if r==16:
                excluded.add((x,y))
            if best is None or len(proof)<len(best[2]):
                best = (x+1,y+1,proof)
    print("sizes",(16,r),"all placements",12*(28-r),"counts",dict(stats),
          "unresolved 1-based starts",unresolved,flush=True)
    if best:
        x,y,proof = best
        print("Shortest retained proof: starts",(x,y),"length",len(proof))
        display(r,proof)
```
