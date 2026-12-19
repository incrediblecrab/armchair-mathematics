```python
from itertools import combinations
from collections import Counter
import json
import numpy as np

def patterns():
    from functools import lru_cache
    w = np.zeros((924, 12), dtype=np.int8)
    for i, s in enumerate(combinations(range(12), 6)):
        w[i, list(s)] = 1
    p = np.array(list(combinations(range(12), 7)))[:, [0,6,1,5,2,4,3]]
    i, j = np.minimum(p[:, :-1], p[:, 1:]), np.maximum(p[:, :-1], p[:, 1:])
    trie = [{}]
    for cut in range(13):
        b = np.where((i < cut) & (cut <= j), w[:, j] >= w[:, i], w[:, i] >= w[:, j])
        for ix in np.flatnonzero(~b.all(axis=2).any(axis=1)):
            u = 0
            for k in w[ix, :cut].tolist() + [2] + w[ix, cut:].tolist():
                if k not in trie[u]:
                    trie[u][k] = len(trie)
                    trie.append({})
                u = trie[u][k]
    def gen(u,v,z,word):
        if len(word) == 19:
            yield word
            return
        for k, states in enumerate((
            (trie[u].get(0),trie[v].get(0),z),
            (trie[u].get(1),v,trie[z].get(0)),
            (u,trie[v].get(1),trie[z].get(1)),
            (trie[u].get(2),trie[v].get(2),trie[z].get(2)))):
            if None not in states:
                yield from gen(*states, word+str(k))
    yield from gen(0,0,0,"")

def indices(n):
    e = np.zeros((n,n),dtype=np.int16)
    for k,(i,j) in enumerate(combinations(range(n),2)):
        e[i,j] = e[j,i] = k
    def edges(k, path):
        p = np.array(list(combinations(range(n),k)))[:,path]
        return e[p[:,:-1], p[:,1:]]
    return e, edges(5,[0,1,2,3,4,0]), edges(7,[0,6,1,5,2,4,3])

e, mc, ap = indices(19)
ij = list(combinations(range(19),2))
stats = Counter()
bycut = Counter()
remaining = []
for word in patterns():
    stats["pair-compatible"] += 1
    anchor = word.index("3")
    # 1 red; -1 blue; 0 undecided.
    val = np.zeros(len(ij), dtype=np.int8)
    for h,(i,j) in enumerate(ij):
        if anchor in (i,j):
            val[h] = 1
        elif (word[j] >= word[i] if i < anchor < j else word[i] >= word[j]):
            val[h] = -1
    if np.any(np.all(val[ap] == -1, axis=1)):
        continue
    stats["three-rank AP-free"] += 1
    for _ in range(len(ij)+1):
        changed = False
        for E, bad in ((ap,-1),(mc,1)):
            col = val[E]
            if ((col == bad).all(axis=1)).any():
                break
            unit = E[((col == bad).sum(axis=1) == E.shape[1]-1) &
                     (col == 0).any(axis=1)]
            if len(unit):
                fix = np.unique(unit[val[unit] == 0])
                val[fix] = -bad
                changed = True
        else:
            if changed:
                continue
            stats["unit-consistent"] += 1
            bycut[anchor] += 1
            red = sum(1 << h for h in np.flatnonzero(val==1).tolist())
            blue = sum(1 << h for h in np.flatnonzero(val==-1).tolist())
            remaining.append((word, hex(red), hex(blue)))
        break
print("core census:",dict(stats), "unit-consistent by cut:", sorted(bycut.items()))
print("free core edges:",sorted(Counter(171-int(r,16).bit_count()-int(b,16).bit_count()
                                        for _,r,b in remaining).items()))
with open("mc5ap7_anchorcores_v1.json","w") as f:
    json.dump(remaining,f)
print("first three cores (physical word, forced red, forced blue; lexicographic bits from 0):",
      remaining[:3])
```
