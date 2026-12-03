```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter

A = [tuple((i+k) % 8 for k in range(5)) for i in range(8)] + [tuple(range(3,8))]*2
B = [tuple(i for i,row in enumerate(A) if j in row) for j in range(8)]
pairs = list(combinations(range(3,8),2))
P = [(a,b) for a,b in combinations(pairs,2) if set(a).isdisjoint(b)]
S = [s for s in product(*B[:3]) if len(set(s))==3]
K = list(combinations(range(4),2))
def bit(u,v):
    return 0 if u==v else 1 << K.index(tuple(sorted((u,v))))

@lru_cache(None)
def path_masks(pairing,j,r):
    a,b = pairing
    group = lambda k: 0 if k<3 else 1 if k in a else 2 if k in b else 3
    others = [group(k) for k in A[r] if k!=j]
    out = set()
    for path in permutations(others):
        m = 0
        for u,v in zip(path,path[1:]):
            m |= bit(u,v)
        out.add(m)
    return tuple(sorted(out))

trees = []
for inds in combinations(range(6),3):
    connected = {0}
    for _ in range(3):
        for i in inds:
            u,v = K[i]
            if u in connected or v in connected:
                connected.update((u,v))
    if len(connected)==4:
        trees.extend(tuple(1<<i for i in order) for order in permutations(inds))
assert len(trees)==16*6

@lru_cache(None)
def tree_exists(m,n,p):
    return any(m&i and n&j and p&k for i,j,k in trees)
def universal(s,pairing):
    return all(tree_exists(*ms) for ms in product(*(path_masks(pairing,j,r)
                                                    for j,r in enumerate(s))))

safe = [s for s in S if all(universal(s,p) for p in P)]
print("universally tree-safe start triples:",len(safe),"of",len(S))
def cover(prefix):
    if len(prefix)==5:
        return prefix
    r = B[0][len(prefix)]
    for s in safe:
        if s[0]==r and all(s[1]!=v[1] and s[2]!=v[2] for v in prefix):
            out = cover(prefix+(s,))
            if out is not None:
                return out
T = cover(())
print("five-triple parity certificate:",T)
if T is not None:
    assert all({s[j] for s in T}==set(B[j]) for j in range(3))
    count=0
    for p,s in product(P,T):
        cases=list(product(*(path_masks(p,j,r) for j,r in enumerate(s))))
        assert all(tree_exists(*ms) for ms in cases)
        count+=len(cases)
    print("projected path triples checked, summing over 5 starts x 15 pairings:",count)
    w=(4,1,5,1,4,1,5)
    cap=[{w[i-1],w[i]}-{1} for i in range(7)]
    types={}
    for d in (1,2,3):
        pos=[p for p in range(7) if p not in (0,d)]
        diff=[p for p in pos if cap[-p]!=cap[(d-p)%7]]
        types[d]=len(diff)
        print("triangle distance",d,"opposite-producing start slots",diff)
    masks=[[frozenset(c) for size in (1,3,5) for c in combinations(rows,size)] for rows in B[:3]]
    hist=Counter(sum(sum(r in m for r,m in zip(s,ms))%2 for s in T) for ms in product(*masks))
    print("passing starts out of five, across all 4096 signature triples:",sorted(hist.items()))
    assert not hist[0] and sum(hist.values())==4096

    examples=[]
    for d in product((1,2,3),repeat=3):
        cases=product(*([c for c in masks[j] if len(c)==types[x]] for j,x in enumerate(d)))
        h=Counter(sum(sum(r in m for r,m in zip(s,ms))%2 for s in T) for ms in cases)
        examples.append((d,sorted(h.items())))
    print("selected distance-stratum histograms:",[v for v in examples if v[0] in
          [(1,1,1),(2,2,2),(3,3,3),(2,2,3),(1,2,3)]])
```
