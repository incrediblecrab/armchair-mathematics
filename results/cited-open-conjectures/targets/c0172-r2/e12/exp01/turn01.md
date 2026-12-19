```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import numpy as np

L = tuple(tuple(map(int, f)) for f in "019 089 126 167 179 236 345 356 789".split())
LM = tuple(f for f in L if f not in ((0, 8, 9), (7, 8, 9)))
def edges(fs):
    return {tuple(sorted(e)) for f in fs for e in combinations(f, 2)}
def adj(fs, v):
    return sorted({u for f in fs if v in f for u in f if u != v})
def rainbow(c, f):
    return len({c[v] for v in f}) == 3

seam = {(i, i+1) for i in range(7)}
forbidden = {e for e in edges(L) - seam if max(e) < 8}
assert set(range(8)) <= set().union(*map(set, LM))
LW = {}
for tail in product(range(4), repeat=7):
    w = (0,) + tail
    if tuple(dict.fromkeys(w)) != tuple(range(max(w)+1)):
        continue
    for extra in product(range(4), repeat=2):
        c = w + extra
        if all(rainbow(c, f) for f in LM) and all(
            any(v in f for f in LM) or
            len({c[u] for u in adj(L, v)}) >= min(3, len(adj(L, v)))
            for v in (8, 9)
        ):
            LW[w] = extra
            break
W = sorted(LW)
assert len(W) == 32
def word(w):
    return ''.join(map(str, w))

@lru_cache(None)
def polygons(path):
    if tuple(sorted((path[0], path[-1]))) in forbidden:
        return ()
    if len(path) == 2:
        return ((),)
    return tuple(
        a+b+((path[0], path[j], path[-1]),)
        for j in range(1, len(path)-1)
        for a in polygons(path[:j+1]) for b in polygons(path[j:])
    )

def wheels():
    for d in range(8, 2, -1):
        for rim in combinations(range(8), d):
            pairs = list(zip(rim, rim[1:]+rim[:1]))
            pieces = []
            for a,b in pairs:
                path = tuple(i%8 for i in range(a, (b if b>a else b+8)+1))
                pieces.append(polygons(path))
            for ps in product(*pieces):
                yield rim, tuple((8,a,b) for a,b in pairs) + sum(ps, ())

# Bit j denotes marking j, not face j.
sub = [sum(1 << m for m in range(256) if m & ~r == 0) for r in range(256)]
def languages(rim, fs):
    hubfaces = sum(1 << i for i,f in enumerate(fs) if 8 in f)
    ans = []
    for w in W:
        bare_ok = len({w[v] for v in rim}) >= 3
        bits = 0
        for h in range(4):
            c = w + (h,)
            r = sum(1 << i for i,f in enumerate(fs) if rainbow(c, f))
            bits |= sub[r] if bare_ok else sub[r] & ~sub[255 ^ hubfaces]
        ans.append(bits)
    return ans

# Keep the published example; recover the other representatives deterministically.
exrim = (0,1,2,3,4,6)
exfs = ((8,1,2),(8,2,3),(8,3,4),(4,5,6),(8,4,6),(6,7,0),(8,6,0),(8,0,1))
e = [i for i,b in enumerate(languages(exrim, exfs)) if (b >> 127) & 1]
assert [word(W[i]) for i in e] == ["01010232"]
rep = {e[0]:(exrim, exfs, 127)}
scanned = 0
for rim, fs in wheels():
    scanned += 1
    assert len(fs) == 8 and not (edges(fs) & forbidden)
    ls = languages(rim, fs)
    once = multi = 0
    for b in ls:
        multi |= once & b
        once |= b
    for i,b in enumerate(ls):
        single = b & ~multi
        if single and i not in rep:
            m = (single & -single).bit_length()-1
            rep[i] = rim, fs, m
    if len(rep) == 32:
        break
assert len(rep) == 32
print("left words", len(W), "representatives", len(rep), "wheel cores scanned", scanned,
      "representative spoke counts", sorted(Counter(len(v[0]) for v in rep.values()).items()))

# Check a positive certificate on the actual joined graph, including all guards.
def verify(w, hk, fs, mark):
    def left(f):
        return tuple(v if v < 8 else v+2 for v in f)
    faces = tuple(map(left,L)) + fs
    marked = tuple(map(left,LM)) + tuple(f for j,f in enumerate(fs) if mark>>j & 1)
    c = list(w) + list(hk) + list(LW[w])
    ee = edges(faces)
    for f in marked:
        missing = set(range(4)) - {c[u] for u in f}
        assert len(missing) == 1
        g = len(c)
        c.append(missing.pop())
        ee.update((u,g) for u in f)
    ns = [set() for _ in c]
    for u,v in ee:
        ns[u].add(v); ns[v].add(u)
    assert all(len({c[u] for u in n}) >= min(3,len(n)) for n in ns)

HK = list(product(range(4), repeat=2))
C = np.array([[w+hk for hk in HK] for w in W], dtype=np.uint8)
P = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
hist = [Counter() for _ in range(4)]
restored = Counter()
lost = Counter()
single_words = set()
best = None
empty = []
for wi,(rim,fs,m) in sorted(rep.items()):
    for ia,ib in combinations(range(len(rim)),2):
        x,y = rim[ia],rim[ib]
        h_arcs = {frozenset((rim[j],rim[j+1])) for j in range(ia,ib)}
        new = []
        for f in fs:
            if 8 not in f:
                new.append(f)
            else:
                arc = frozenset(f)-{8}
                new.append(tuple(9 if u==8 and arc not in h_arcs else u for u in f))
        new = tuple(new) + ((x,8,9),(y,8,9))
        assert not edges(new) & forbidden
        multiplicities = Counter(tuple(sorted(pair)) for f in new for pair in combinations(f,2))
        assert max(multiplicities.values()) == 2
        assert {e for e,n in multiplicities.items() if n==1} == seam | {(0,7)}
        rr = [(C[:,:,a]!=C[:,:,b]) & (C[:,:,a]!=C[:,:,d]) & (C[:,:,b]!=C[:,:,d])
              for a,b,d in new]
        ok0 = np.ones(C.shape[:2],dtype=bool)
        for j in range(8):
            if m>>j & 1:
                ok0 &= rr[j]
        ok_bare = ok0.copy()
        for v in (8,9):
            if not any((m>>j & 1) and v in f for j,f in enumerate(new[:8])):
                mask = np.bitwise_or.reduce(1 << C[:,:,adj(new,v)],axis=2)
                ok_bare &= P[mask] >= 3
        for t in range(4):
            mark = m | (t<<8)
            ok = ok_bare.copy() if t==0 else ok0.copy()
            if t&1: ok &= rr[8]
            if t&2: ok &= rr[9]
            inds = np.flatnonzero(ok.any(axis=1)).tolist()
            hist[t][len(inds)] += 1
            restored[t] += int(any(j!=wi for j in inds))
            lost[t] += int(wi not in inds)
            if not inds:
                empty.append((word(W[wi]),x,y,new,mark))
                continue
            j = inds[0]
            hk = HK[int(np.flatnonzero(ok[j])[0])]
            verify(W[j], hk, new, mark)
            if len(inds)==1:
                single_words.add(j)
            record = (len(inds), word(W[j]), word(W[wi]), x, y, new, mark, hk, LW[W[j]])
            if best is None or record < best:
                best = record
for t in range(4):
    print("new-face marking",t,"tested",sum(hist[t].values()),
          "surviving-word histogram",sorted(hist[t].items()),
          "restored a previously excluded word",restored[t],"lost original word",lost[t])
print("distinct singleton words after splitting",len(single_words))
print("sharpest positive (size, witness word, source word, x, y, faces, marking bitmask, hk, left 89)",best)
print("empty intersections",len(empty),"first",empty[:1])
```
