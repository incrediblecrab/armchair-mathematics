```python
from itertools import combinations
from collections import Counter
import tempfile
import numpy as np

def longest(words, cuts):
    # Input words are in cyclic order after the anchor; paths use linear order.
    batch, n = words.shape
    pos = (np.arange(n)[:, None] + np.asarray(cuts)) % n
    v = np.take_along_axis(words.T, pos, axis=0)
    L = np.ones((n, batch), dtype=np.uint8)
    R = L.copy()
    best = L[0].copy()
    for d in range(1, n):
        red = np.where(pos[:-d] < pos[d:], v[:-d] >= v[d:], v[:-d] <= v[d:])
        L, R = (np.maximum(L[:-1], 1 + red * R[1:]),
                np.maximum(R[1:], 1 + red * L[:-1]))
        # The first vertex can be interior, not just 0 or n-1. For a fixed
        # first vertex, expanding the opposite boundary cannot hurt.
        best = np.maximum(best, np.maximum(L[-1], R[0]))
    return best

def direct(w, k):
    n = len(w)
    order = list(range(k, n)) + list(range(k))
    p = (0, 9, 1, 8, 2, 7, 3, 6, 4, 5)
    for s in combinations(order, 10):
        for t in (s, s[::-1]):
            if all(w[min(t[i],t[j])] >= w[max(t[i],t[j])] for i,j in zip(p,p[1:])):
                return True
    return False

def pair_trie(a, b):
    rows = []
    for h in combinations(range(a+b), b):
        w = bytearray(a+b)
        for i in h:
            w[i] = 1
        e = 0
        for bit in w:
            e += 2*bit-1
            if a+e > 9:
                break
        else:
            rows.append(bytes(w))
    W = np.frombuffer(b''.join(rows), np.uint8).reshape(-1, a+b)
    trie = [{}]
    by_cut = []
    for k in range(a+b+1):
        m = longest(W, k)
        assert np.all(m >= max(a,b))
        if k in (0, (a+b)//2, a+b):
            i = len(rows)//3
            assert bool(m[i] >= 10) == direct(rows[i], k)
        ids = np.flatnonzero(m < 10)
        by_cut.append(len(ids))
        for i in ids:
            w = rows[i]
            node = 0
            for z in w[:k] + b'\x02' + w[k:]:
                nxt = trie[node].get(z)
                if nxt is None:
                    nxt = len(trie)
                    trie[node][z] = nxt
                    trie.append({})
                node = nxt
    print("corrected pair", (a,b), "surviving cuts", by_cut, "total", sum(by_cut), flush=True)
    return trie

T = {s: pair_trie(*s) for s in ((9,9), (8,9), (9,8))}

def join(sizes):
    a,b,c = sizes
    A,B,C = T[a,b],T[a,c],T[b,c]
    N = a+b+c
    w = bytearray()
    # Read the three projections synchronously. A cut advances all three tries.
    def dfs(i,j,k,cut):
        if len(w) == N and cut >= 0:
            yield bytes(w), cut
            return
        x,y,z = A[i],B[j],C[k]
        if 0 in x and 0 in y:
            w.append(0)
            yield from dfs(x[0],y[0],k,cut)
            w.pop()
        if 1 in x and 0 in z:
            w.append(1)
            yield from dfs(x[1],j,z[0],cut)
            w.pop()
        if 1 in y and 1 in z:
            w.append(2)
            yield from dfs(i,y[1],z[1],cut)
            w.pop()
        if cut < 0 and 2 in x and 2 in y and 2 in z:
            yield from dfs(x[2],y[2],z[2],len(w))
    yield from dfs(0,0,0,-1)

out = {}
for sizes in ((9,9,9), (8,9,9), (9,8,9), (9,9,8)):
    n = sum(sizes)
    buf, cuts, kept, goodcuts = [], [], [], []
    hist = Counter()
    def flush():
        if not buf:
            return
        W = np.frombuffer(b''.join(buf), np.uint8).reshape(-1,n)
        K = np.array(cuts)
        lengths = longest(W, K)
        hist.update(map(int,lengths))
        ok = lengths < 10
        kept.append(W[ok])
        goodcuts.append(K[ok].astype(np.uint8))
        buf.clear()
        cuts.clear()
    for w,k in join(sizes):
        buf.append(w)
        cuts.append(k)
        if len(buf) == 2048:
            flush()
    flush()
    W = np.concatenate(kept)
    K = np.concatenate(goodcuts)
    key = ''.join(map(str,sizes))
    out['w'+key], out['k'+key] = W,K
    print("triple",sizes,"pair-compatible",sum(hist.values()),
          "by exact longest forced path",sorted(hist.items()),
          "surviving by cut",np.bincount(K,minlength=n+1).tolist(),flush=True)
with tempfile.NamedTemporaryFile(dir='.', prefix='anchor-level-survivors-', suffix='.npz', delete=False) as f:
    np.savez_compressed(f, **out)
    print("Reconstructible survivor data (0,1,2 = levels; k = neighbors before cut in anchor order):",f.name)
```
