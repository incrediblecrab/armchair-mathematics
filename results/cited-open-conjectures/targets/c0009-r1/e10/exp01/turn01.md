```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="p7c5_grid_", dir=".")).resolve()
print("WORK", work, flush=True)
src = r'''
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache

ALT = (0,6,1,5,2,4,3)
TRAV = (ALT, tuple(6-i for i in ALT))

def hole_patterns():
    yield from ((h,) for h in combinations(range(5),3))
    yield from ((h,(k,)) for h in combinations(range(5),2) for k in range(5))
    yield from (tuple((k,) for k in ks)
                for ks in combinations_with_replacement(range(5),3))

def sizes(holes):
    return tuple(6-sum(k in h for h in holes) for k in range(5))

# Maximal forward blue graph: all same-column edges and all inversions are red.
# A forbidden two-letter subsequence rules out its entire interleaving,
# regardless of the choices of blue edges or of the row matching.
def forced_red(word, path):
    return all(word[min(i,j)] >= word[max(i,j)] for i,j in zip(path,path[1:]))

BAD = tuple(w for w in product(range(2),repeat=7)
            if any(forced_red(w,t) for t in TRAV))

def subseq(pat, w):
    it = iter(w)
    return all(x in it for x in pat)

@lru_cache(None)
def pair_geometry(m,n):
    valid = []
    for z in combinations(range(m+n),m):
        lo = set(z)
        w = tuple(int(i not in lo) for i in range(m+n))
        if not any(subseq(p,w) for p in BAD):
            valid.append(w)
    assert valid
    # req[s][k]: minimum number of opposite-column vertices preceding
    # occurrence k of symbol s, over every feasible two-column order.
    req = []
    for s,sz in ((0,m),(1,n)):
        req.append(tuple(min([i for i,x in enumerate(w) if x==s][k]-k
                             for w in valid) for k in range(sz)))
    return tuple(valid), tuple(req)

@lru_cache(None)
def prerequisites(sz):
    need = [[[0]*5 for _ in range(m)] for m in sz]
    for i,j in combinations(range(5),2):
        _, (a,b) = pair_geometry(sz[i],sz[j])
        for k,r in enumerate(a):
            need[i][k][j] = r
        for k,r in enumerate(b):
            need[j][k][i] = r
    return need

def word_bound(sz):
    need = prerequisites(sz)
    @lru_cache(None)
    def rec(c):
        if c==sz:
            return 1
        ans=0
        for i,k in enumerate(c):
            if k<sz[i] and all(c[j]>=r for j,r in enumerate(need[i][k])):
                q=list(c); q[i]+=1
                ans+=rec(tuple(q))
        return ans
    return rec((0,)*5)
'''
(work/"grid.py").write_text(src)
exec(src)
holes = list(hole_patterns())
groups = Counter(sizes(h) for h in holes)
assert len(holes)==len(set(holes))==95 and len(groups)==35
print("hole classes by number of affected rows:", sorted(Counter(map(len,holes)).items()))
print("two-column forced-red seven-letter words:", len(BAD))
pairs = sorted({(s[i],s[j]) for s in groups for i,j in combinations(range(5),2)})
for m,n in pairs:
    v,(a,b) = pair_geometry(m,n)
    @lru_cache(None)
    def count(i,j):
        if (i,j)==(m,n): return 1
        return ((count(i+1,j) if i<m and j>=a[i] else 0)
                +(count(i,j+1) if j<n and i>=b[j] else 0))
    print("pair", (m,n), "feasible orders",len(v),"precedence-only orders",count(0,0))
bounds = sorted((word_bound(s),s) for s in groups)
print("rank-word upper bounds after common pair precedences:",
      "min",bounds[0],"median",bounds[17],"max",bounds[-1],"sum",sum(x for x,_ in bounds))
```
