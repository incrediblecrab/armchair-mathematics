```python
import os, tempfile, time
from functools import lru_cache
from importlib.util import find_spec
from math import factorial
import networkx as nx
import numpy as np

def parts(n, lo=1):
    if n == 0:
        yield ()
    for j in range(lo, n + 1):
        for rest in parts(n - j, j):
            yield (j,) + rest

def rooted(G, v, parent):
    return tuple(sorted(rooted(G, w, v) for w in G[v] if w != parent))

# Low nibble: size of the still-open root component. Nibble j>=1:
# number of closed components of size j. No nibble overflows for s<=15.
def open_counts(R):
    a = {1: 1}
    for child in R:
        b = {}
        for u, x in a.items():
            for v, y in attachment(child):
                k = u + v
                b[k] = b.get(k, 0) + x*y
        a = b
    return a

@lru_cache(maxsize=512)
def attachment(R):
    b = {}
    for k, x in open_counts(R).items():
        j = k & 15
        closed = k - j + (1 << (4*j))
        b[k] = b.get(k, 0) + x
        b[closed] = b.get(closed, 0) + x
    return tuple(b.items())

def matrices(s):
    P = list(parts(s))
    col = {sum(1 << (4*j) for j in lam): i for i, lam in enumerate(P)}
    D = [1]
    for j in range(1, s+1):
        D = [x-y for x, y in zip(D+[0]*j, [0]*j+D)]
    deg = s*(s-1)//2
    B = []
    for lam in P:
        a = D.copy()
        for j in lam:
            for k in range(j, len(a)):
                a[k] += a[k-j]
        assert not any(a[deg+1:])
        B.append(a[:deg+1])
    B = np.array(B, dtype=np.int64)
    assert int(np.abs(B).max()) * 2**(s-1) < 2**60
    signs = np.array([(-1)**(s-len(lam)) for lam in P], dtype=np.int64)
    rows, graphs = [], []
    for G in nx.nonisomorphic_trees(s):
        a = np.zeros(len(P), dtype=np.int64)
        for k, count in open_counts(rooted(G, 0, -1)).items():
            j = k & 15
            a[col[k-j+(1 << (4*j))]] += count
        assert int(a.sum()) == 2**(s-1)
        rows.append(a*signs)
        graphs.append(nx.to_graph6_bytes(G, nodes=sorted(G), header=False).strip())
    X = np.array(rows)
    N = X @ B
    assert np.all(N.sum(axis=1) == factorial(s))
    return P, X, N, np.array(graphs)

def pivot_trees(A, p=1000003):
    M = np.ascontiguousarray(A.T % p)
    r, piv = 0, []
    for j in range(M.shape[1]):
        nz = np.flatnonzero(M[r:, j])
        if not len(nz):
            continue
        i = r + int(nz[0])
        M[[i,r]] = M[[r,i]]
        row = M[r,j:] * pow(int(M[r,j]), -1, p) % p
        M[r+1:,j:] = (M[r+1:,j:] - M[r+1:,j,None]*row) % p
        piv.append(j)
        r += 1
        if r == len(M):
            break
    return np.array(piv, dtype=np.int32)

def mass_two(s, P, X, N, graphs):
    # The fingerprint is only an index. Every equal-N pair of sums must
    # land in one bucket, and all fingerprint ties are checked over Z.
    rng = np.random.default_rng(s)
    h = N.astype(np.uint64) @ rng.bit_generator.random_raw(N.shape[1])
    n = len(h)
    buckets = 1
    while n*(n+1)//(2*buckets) > 400000:
        buckets *= 2
    groups = [np.flatnonzero(h % np.uint64(buckets) == u).astype(np.int32)
              for u in range(buckets)]
    eqN = nonzeroX = 0
    examples = []
    for b in range(buckets):
        blocks = []
        for u, I in enumerate(groups):
            v = (b-u) % buckets
            if u > v:
                continue
            J = groups[v]
            if u == v:
                i,j = np.triu_indices(len(I))
                blocks.append(I[i]*n + I[j])
            else:
                blocks.append((I[:,None]*n + J).ravel())
        pairs = np.concatenate(blocks)
        keys = h[pairs//n] + h[pairs%n]
        order = np.argsort(keys, kind="stable")
        keys, pairs = keys[order], pairs[order]
        shift = 1
        while shift < len(keys):
            ties = np.flatnonzero(keys[:-shift] == keys[shift:])
            if not len(ties):
                break
            for start in range(0, len(ties), 1024):
                t = ties[start:start+1024]
                i,j = np.divmod(pairs[t], n)
                k,l = np.divmod(pairs[t+shift], n)
                same = np.all(N[i]+N[j] == N[k]+N[l], axis=1)
                eqN += int(same.sum())
                i,j,k,l = i[same],j[same],k[same],l[same]
                diff = X[i]+X[j]-X[k]-X[l]
                new = np.flatnonzero(np.any(diff != 0, axis=1))
                nonzeroX += len(new)
                for t0 in new[:max(0,4-len(examples))]:
                    f = int(np.flatnonzero(diff[t0])[0])
                    ids = [int(a[t0]) for a in (i,j,k,l)]
                    examples.append((ids, [graphs[z].decode() for z in ids],
                                     P[f], int(diff[t0,f])))
            shift += 1
    return eqN, nonzeroX, examples

print("optional lattice packages:",
      {x:find_spec(x) is not None for x in ("flint","fpylll","cypari2")}, flush=True)
data = {}
for s in range(12,16):
    start = time.monotonic()
    P,X,N,G = matrices(s)
    px,pn = pivot_trees(X),pivot_trees(N)
    data.update({f"X{s}":X, f"N{s}":N, f"G{s}":G, f"px{s}":px, f"pn{s}":pn})
    print("s,trees,modular_X_rank,modular_N_rank:", s,len(G),len(px),len(pn),flush=True)
    eq, new, examples = mass_two(s,P,X,N,G)
    print("unordered mass-2 comparisons with equal N; of these unequal X:",
          eq,new,"examples (+,+,-,-):",examples,"seconds:",round(time.monotonic()-start,1),
          flush=True)
fd, path = tempfile.mkstemp(prefix="hub_relation_", suffix=".npz", dir=".")
with os.fdopen(fd,"wb") as f:
    np.savez_compressed(f, **data)
print("matrix archive:", os.path.basename(path), flush=True)
```
