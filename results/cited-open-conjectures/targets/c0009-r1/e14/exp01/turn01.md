```python
from itertools import product
from functools import lru_cache
from collections import Counter
import time
import numpy as np

blocks = [
    [512,928,1023,512,1023,512,1023,1023,1023],
    [1 << i for i in range(10)],
    [0,3,11,131,15,31,191,511,95,511,1023],
    [0,3,31,95] + [511]*6,
    [511,511,0,511,511,0,511,95,0],
]
n = sum(map(len, blocks))
off = np.cumsum([0] + list(map(len, blocks))).tolist()
S = np.zeros((n,n), dtype=np.int64)
interfaces = []
for s in range(5):
    for t in range(s+1, 5):
        if t == s+1:
            M = np.array([[(y & x) == y if s == 0 else (x & y) == x
                           for y in blocks[t]] for x in blocks[s]], dtype=np.int64)
            interfaces.append(M)
        else:
            M = 1
        S[off[s]:off[s+1],off[t]:off[t+1]] = M
closure = interfaces[0]
for M in interfaces[1:]:
    closure = closure @ M
S[:off[1],off[4]:] = (closure == 0)
U = np.triu(np.ones_like(S), 1)

def counts(B):
    R = U-B
    direct = reflected = R
    for length in range(3,13):
        direct, reflected = (
            R * (reflected[::-1].cumsum(axis=0)[::-1] - reflected),
            R * (direct.cumsum(axis=1) - direct),
        )
    return int(direct.sum()), int(reflected.sum())

def independent_red(B):
    @lru_cache(None)
    def f(i,j,length,high_first):
        if B[i,j] or j-i+1 < length:
            return 0
        if length == 2:
            return 1
        if high_first:
            return sum(f(i,t,length-1,False) for t in range(i+length-2,j))
        return sum(f(t,j,length-1,True) for t in range(i+1,j-length+3))
    return tuple(sum(f(i,j,12,h) for i in range(n) for j in range(i+11,n))
                 for h in (False,True))

def blue_check(B):
    B2 = B @ B
    B4 = B2 @ B2
    return int(B4.sum()), int((B*B4).sum())

p,c = blue_check(S)
r = counts(S)
print("seed: blue edges, increasing blue P5, (direct,reflected,C5):",
      int(S.sum()), p, (*r,c), flush=True)
assert r == independent_red(S) == (2,2) and c == 0

def edge(u,v):
    return (min(u,v),max(u,v))

def shared_edges(K):
    assert len(K) == 12 and all(S[u,v] == 0 for u in K for v in K if u<v)
    zig = [z for t in range(6) for z in (t,11-t)]
    E = lambda w: {edge(K[i],K[j]) for i,j in zip(w,w[1:])}
    common = E(zig) & E([11-i for i in zig])
    assert common == {(K[i],K[11-i]) for i in range(6)}
    return sorted(common)

left = shared_edges([0,3,5,*range(9,18)])
right = shared_edges([*range(31,40),42,45,48])
print("addition choices:", left, right, flush=True)

def cycles(B):
    out = [np.flatnonzero(row).tolist() for row in B]
    close = [set(row) for row in out]
    for a in range(n):
        for b in out[a]:
            for c in out[b]:
                for d in out[c]:
                    for e in close[a].intersection(out[d]):
                        yield ((a,b),(b,c),(c,d),(d,e),(a,e))

def search(add,deadline):
    B = S.copy()
    for e in add:
        B[e] = 1
    assert counts(B) == (0,0)
    cs = list(cycles(B))
    assert len(cs) == blue_check(B)[1]
    full = sorted({tuple(sorted(e for e in cyc if e not in add)) for cyc in cs})
    # If deleting e alone creates a red path, every deletion set containing e fails.
    fatal = set()
    for e in sorted({e for C in full for e in C}):
        B[e] = 0
        if any(counts(B)):
            fatal.add(e)
        B[e] = 1
    clauses = sorted({frozenset(C)-fatal for C in full},
                     key=lambda C:(len(C),tuple(sorted(C))))
    small = []
    for C in clauses:
        if not any(D <= C for D in small):
            small.append(C)
    seen = set()
    stats = Counter()
    def dfs(live,deleted):
        if time.monotonic() > deadline:
            raise TimeoutError
        if deleted in seen:
            return None
        seen.add(deleted)
        stats['nodes'] += 1
        if deleted and any(counts(B)):
            stats['red-prunes'] += 1
            return None
        if not live:
            assert counts(B) == independent_red(B) == (0,0) and blue_check(B)[1] == 0
            return sorted(deleted)
        C = live[0]
        for e in sorted(C, key=lambda e:(-sum(e in D for D in live),e)):
            B[e] = 0
            ans = dfs([D for D in live if e not in D],deleted | {e})
            B[e] = 1
            if ans is not None:
                return ans
        return None
    try:
        ans = dfs(small,frozenset())
        status = "HIT" if ans is not None else "excluded"
    except TimeoutError:
        ans,status = None,"unfinished"
    return status,ans,(len(cs),len(fatal),len(small[0]) if small else None,
                       stats['nodes'],stats['red-prunes'])

summary = Counter()
details = []
for e,f in product(left,right):
    status,ans,data = search((e,f),time.monotonic()+5)
    summary[status] += 1
    details.append(data)
    if status != "excluded":
        print(status, "add", (e,f), "delete", ans, "data", data, flush=True)
    if status == "HIT":
        break
print("two-addition results:", dict(summary))
print("root C5 range:", min(d[0] for d in details), max(d[0] for d in details))
print("smallest deletable root clause sizes:", dict(Counter(d[2] for d in details)))
print("total DFS nodes, additional red prunes:", tuple(map(sum,zip(*(d[3:] for d in details)))))
```
