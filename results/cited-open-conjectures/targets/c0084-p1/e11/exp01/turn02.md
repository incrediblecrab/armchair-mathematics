```python
from pathlib import Path
import numpy as np
from collections import Counter, defaultdict
from functools import lru_cache

out = Path("/home/runner/work/_temp/w/lookup18-0ocn2nay")
assert (out/"group.npz").is_file(), "turn-1 data unavailable"
g = np.load(out/"group.npz")
R, P, S, M, L, off = (g[k] for k in ("R","P","S","M","length","off"))
D = [np.empty((1,0), dtype=np.int32)] + [
    np.load(out/f"d{i}.npy", mmap_mode="r") for i in range(1,19)]
B = np.load(out/"orbitball.npy")
letters = "abcd"

@lru_cache(None)
def word(v):
    return word(int(P[v])) + letters[S[v]] if v else ""

@lru_cache(None)
def elt(w):
    return int(R[elt(w[:-1]), letters.index(w[-1])]) if w else 0

def ideal(v):
    a = np.array([0], dtype=np.int32)
    for c in word(v):
        a = np.union1d(a, R[a,letters.index(c)])
    return a

@lru_cache(None)
def le(v,w):
    while w and v and L[v] <= L[w]:
        s = S[w]
        if 0 <= R[v,s] < v:
            v = int(R[v,s])
        w = int(P[w])
    return not v

@lru_cache(None)
def maximum(p):
    for s in (2,3):
        if R[p,s] > p:
            p = int(R[p,s])
    assert M[p]
    return p

trans = [str.maketrans(letters, a+b) for a in ("ab","ba") for b in ("cd","dc")]
@lru_cache(None)
def orb(v):
    return tuple(elt(word(v).translate(t)) for t in trans)

def canon(t):
    return min(zip(*(orb(v) for v in t)))

deg = np.zeros(len(P), dtype=np.int32)
counts = Counter()
seeds = defaultdict(set)
rows = []
for w0 in B:
    w = int(w0)
    I = ideal(w)
    k = int(L[w])
    deg[I] = L[I]
    for j in range(1,k+1):
        vv = I[(I>=off[j]) & (I<off[j+1])]
        np.add.at(deg, D[j][vv-off[j]].ravel(), 1)
    assert deg[I].min() >= k and deg[w] == k
    positive = I[deg[I] > k]
    elig = defaultdict(list)
    inelig = defaultdict(list)
    for v0 in positive:
        v = int(v0)
        down = D[L[v]][v-off[L[v]]]
        for x0 in down[M[down] & (deg[down] == k)]:
            (elig if M[v] else inelig)[int(x0)].append(v)
    for x, ee in elig.items():
        if min(int(L[y])-int(L[x]) for y in ee) == 1:
            continue
        counts["no positive cover, positive eligible jump"] += 1
        if len(ee) != 1:
            continue
        y, = ee
        counts["unique eligible positive jump"] += 1
        rows.append((x,y,w))
        nbs = set(inelig[x])
        for p0 in positive:
            p = int(p0)
            m = maximum(p)
            if le(y,m) or not le(x,p):
                continue
            t = (x,p,m,y)
            seeds["any positive p"].add(t)
            if M[p]:
                seeds["maximal p"].add(t)
            if p in nbs:
                seeds["positive ineligible neighbor"].add(t)
                if L[p] == L[x]+1:
                    seeds["positive ineligible cover"].add(t)

print("reconstructed neighborhood counts:", dict(counts))
print("unique-jump (x,y,w) raw/orbits:", len(rows),len({canon(r) for r in rows}))
for tag,st in seeds.items():
    co = sorted({canon(t) for t in st})
    print(tag, "tuples/raw,orbits:", len(st),len(co),
          "distinct (x,m,y) orbits:",len({canon((x,m,y)) for x,p,m,y in st}))
    if len(co) <= 35:
        print("  orbit representatives (x,p,m,y):",
              [" ".join(map(word,t)) for t in co])
    np.save(out/(tag.replace(" ","_")+".npy"), np.array(sorted(st),dtype=np.int32))
np.save(out/"unique_jump_rows.npy", np.array(rows,dtype=np.int32))
print("primary in reconstructed cover seeds:",
      tuple(map(elt,("bcacd","bcacbd","bcacbdc","cacbcacd")))
      in seeds["positive ineligible cover"])
```
