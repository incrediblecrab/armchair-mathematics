```python
from collections import defaultdict, Counter

# p,q count edges. Sector i consists of two internally disjoint paths
# from x_i to x_(i+1), with a wheel hub adjacent to their union.
# The central hub is adjacent to the union of the inner (p-edge) paths.
# First try the sufficient restriction: all hubs color 3, all rims colors 0,1,2.
C = range(3)
def bit(a):
    return 1 << a

# (left endpoint, right endpoint, first neighbor, last neighbor, palette)
T = frozenset((a,b,b,a,bit(a)|bit(b)) for a in C for b in C)
tables, seen = [], {}
while T not in seen:
    assert len(tables) < 100
    seen[T] = len(tables)+1
    tables.append(T)
    T = frozenset((a,d,f,b,m|bit(d))
                  for a,b,f,l,m in T for d in C if l != d)
print("path representatives (length, count):",
      [(i+1,len(t)) for i,t in enumerate(tables)])
print("first repeated path length, identical earlier length:", len(tables)+1, seen[T])

# Cut state: current junction color, mask of the two path-neighbor
# colors supplied by the preceding sector. All hubs supply color 3.
states = [(a,m) for a in C for m in range(1,7)]
index = {s:i for i,s in enumerate(states)}
starts = [i for i,(a,m) in enumerate(states) if a == 0]
def transfer(P,Q):
    outer = defaultdict(list)
    for a,b,f,l,m in Q:
        outer[a,b].append((f,l,m))
    sectors = set()
    for a,b,f,l,m in P:
        for g,k,t in outer[a,b]:
            if (m|t) == 7:  # sector hub
                sectors.add((a,b,bit(f)|bit(g),bit(l)|bit(k),m))
    rows = [0]*(8*len(states))
    for a,b,left,right,m in sectors:
        j = index[b,right]
        for old in range(1,7):
            if (left|old).bit_count() < 2:  # junction sees 3 and needs two more
                continue
            i = index[a,old]
            for acc in range(8):
                rows[8*i+acc] |= 1 << (8*j+(acc|m))
    return rows

def orbit(rows):
    # The six walks start with empty central palette. By color symmetry
    # their junction can be fixed to 0; each must close at its own cut state.
    X = tuple(1 << (8*i) for i in starts)
    visited, accepts = {}, []
    while X not in visited:
        assert len(accepts) < 150
        visited[X] = len(accepts)
        accepts.append(any((r >> (8*i+7)) & 1 for r,i in zip(X,starts)))
        nxt = []
        for r in X:
            y = 0
            while r:
                t = r & -r
                y |= rows[t.bit_length()-1]
                r ^= t
            nxt.append(y)
        X = tuple(nxt)
    return accepts, visited[X]

bad, stats = [], Counter()
for p,P in enumerate(tables,1):
    for q,Q in enumerate(tables,1):
        if (p,q) == (1,1):
            continue  # not a simple sector rim
        ans,mu = orbit(transfer(P,Q))
        period = len(ans)-mu
        stats[mu,period] += 1
        def ok(n):
            return ans[n if n < mu else mu+(n-mu)%period]
        failed = [n for n in range(3,max(3,mu)+period) if not ok(n)]
        if failed:
            bad.append((p,q,failed,mu,period))
print("sector-orbit (preperiod,period): number of path-class pairs:", sorted(stats.items()))
print("pairs failing the common-hub restriction at some n>=3:", len(bad))
print("failures (p,q,n representatives,preperiod,period):", bad[:100])
```
