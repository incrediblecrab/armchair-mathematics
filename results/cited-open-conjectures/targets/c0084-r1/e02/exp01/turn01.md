```python
from itertools import combinations, product
from collections import Counter
import numpy as np

def scan(n):
    # Ranks in the ordered alphabet 1,...,n,-n,...,-1; b-r is negation.
    b = 2*n + 1
    full = (1 << n) - 1
    J0 = full ^ 1 ^ 4
    def window(v):
        return tuple(int(r if r <= n else r-b) for r in v)
    def nodes(mask):
        return tuple(i+1 for i in range(n) if int(mask) & (1 << i))

    windows = []
    for A in combinations(range(1, n+1), 3):
        tail = [b-i for i in range(1, n+1) if i not in A]
        for signs in product((False, True), repeat=3):
            triple = [b-a if s else a for a, s in zip(A, signs)]
            for a in triple:
                windows.append([a] + sorted((v for v in triple if v != a), reverse=True) + tail)
    X = np.array(sorted(windows), dtype=np.int16)
    N = len(X)
    assert N == {7: 840, 8: 1344}[n]
    index = np.full((b,b,b), -1, dtype=np.int16)
    index[X[:,0], X[:,1], X[:,2]] = np.arange(N)

    def desc(Y):
        D = (Y[:,-1] > n).astype(np.int16) << (n-1)
        for i in range(n-1):
            D |= (Y[:,i] > Y[:,i+1]).astype(np.int16) << i
        return D

    def length(Y):
        L = (Y > n).sum(axis=1)
        for i, j in combinations(range(n), 2):
            L += Y[:,i] > Y[:,j]
            L += Y[:,i] > b-Y[:,j]
        return L

    labels, maps, simple = [], [], []
    def reflection(name, swaps, is_simple):
        f = np.arange(b, dtype=np.int16)
        for i, j in swaps:
            f[i], f[j] = j, i
        if is_simple:
            simple.append(len(maps))
        labels.append(name)
        maps.append(f)

    for i in range(1,n+1):
        reflection(f"flip({i})", [(i,b-i)], i == n)
    for i,j in combinations(range(1,n+1), 2):
        reflection(f"swap({i},{j})", [(i,j),(b-i,b-j)], j == i+1)
        reflection(f"swap({i},-{j})", [(i,b-j),(b-i,j)], False)
    maps = np.array(maps)
    assert len(maps) == n*n and len(simple) == n

    L, D = length(X), desc(X)
    assert np.all((D & J0) == J0)
    proj = np.empty((N,n*n), dtype=np.int16)
    endpoint_D = np.empty_like(proj)
    up = np.empty(proj.shape, dtype=bool)
    for t, f in enumerate(maps):
        Y = f[X]
        proj[:,t] = index[Y[:,0], np.maximum(Y[:,1],Y[:,2]), np.minimum(Y[:,1],Y[:,2])]
        endpoint_D[:,t] = desc(Y)  # Actual tx, not its maximal lift.
        ly = length(Y)
        assert np.all(ly != L)
        up[:,t] = ly > L
    assert np.all(proj >= 0) and np.array_equal((~up).sum(axis=1), L)

    # lower[w,x] is the signed-permutation sorted-prefix rank test.
    lower = np.ones((N,N), dtype=bool)
    for k in range(1,n+1):
        for col in np.sort(X[:,:k], axis=1).T:
            lower &= col[:,None] >= col[None,:]

    # Independently verify every lower set by the subword recurrence:
    # if w=s*v, I_w projects to the union of the projections of I_v and s*I_v.
    base = int(L.argmin())
    assert L[base] == (n-3)**2+1 and lower[base,base] and lower[base].sum() == 1
    for w in np.argsort(L):
        if w == base:
            continue
        t = next(t for t in simple if L[proj[w,t]] == L[w]-1)
        v = proj[w,t]
        assert np.array_equal(maps[t][X[w]], X[v])
        assert np.array_equal(lower[w], lower[v] | lower[v,proj[:,t]])

    counts, retained_hist = Counter(), Counter()
    best_hit = best_mixed = best_any = None
    for w in range(N):
        inside = lower[w]
        degree = inside[proj].sum(axis=1)  # Keep all n^2 labels, including coset stabilizers.
        assert degree[w] == L[w] and np.all(degree[inside] >= L[w])
        zero = inside & (degree == L[w])
        positive = inside & (degree > L[w])
        # Positivity anywhere is tested independently of reflection adjacency.
        # Every positive z has a positive maximal lift above it in I_w.
        rows = np.flatnonzero(zero & lower[positive].any(axis=0))
        counts["comparable_pairs"] += int(inside.sum())
        counts["zero_pairs"] += int(zero.sum())
        counts["zero_with_positive_above"] += len(rows)
        if not len(rows):
            continue
        K = (D[w] & D[rows])[:,None]
        P = up[rows] & positive[proj[rows]]
        keeps_K = (endpoint_D[rows] & K) == K
        p = P.sum(axis=1)
        r = (P & keeps_K).sum(axis=1)
        assert np.all(p > 0), "positive above, but ordinary lookup failed"
        retained_hist.update(map(int,r))
        counts["some_positive_endpoint_excluded"] += int(np.sum(p > r))
        counts["all_positive_endpoints_excluded"] += int(np.sum(r == 0))
        counts["tops_with_hit"] += int(np.any(r == 0))
        for j, x in enumerate(rows):
            key = (int(r[j]), -int(p[j]-r[j]), int(L[w]), int(L[x]), w, int(x))
            if r[j] == 0:
                if best_hit is None or key < best_hit:
                    best_hit = key
            elif r[j] < p[j]:
                if best_mixed is None or key < best_mixed:
                    best_mixed = key
            if best_any is None or key < best_any:
                best_any = key

    print(f"B{n}: tops={N}, J0={nodes(J0)}", dict(counts))
    print("Histogram: number of positive actual neighbors retaining K -> number of tested positive-above zero pairs:",
          dict(sorted(retained_hist.items())))
    sample = best_hit or best_mixed or best_any
    if sample is None:
        return
    w, x = sample[-2:]
    K = int(D[w] & D[x])

    # Rebuild the sample without any coset projection: rank tests in S_{2n}
    # on the full signed windows, counting all left reflections at each endpoint.
    def extended(A):
        return np.concatenate((A,b-A[:,::-1]),axis=1)
    def below(A, v):
        E, V = extended(A), extended(v[None,:])[0]
        ok = np.ones(len(E), dtype=bool)
        for k in range(1,2*n+1):
            ok &= (np.sort(E[:,:k],axis=1) <= np.sort(V[:k])).all(axis=1)
        return ok
    def direct_degree(y):
        return int(below(maps[:,y], X[w]).sum())

    assert below(X[x:x+1], X[w])[0] and direct_degree(X[x]) == L[w]
    print("HIT" if best_hit else "NO HIT; example with positive defect above x",
          "K=",nodes(K),"x=",window(X[x]),"w=",window(X[w]),
          "length(x),length(w),degree(x)=", (int(L[x]),int(L[w]),direct_degree(X[x])))
    Y = maps[:,X[x]]
    eligible = below(Y,X[w]) & (length(Y) > L[x])
    actual_P, actual_retained, maximal_neighbors = [], [], []
    for t in np.flatnonzero(eligible):
        y = Y[t]
        dy = direct_degree(y)
        dr = int(desc(y[None,:])[0])
        entry = (labels[t], window(y), int(length(y[None,:])[0]), dy)
        if dr & K == K:
            maximal_neighbors.append(entry)
        if dy > L[w]:
            assert below(X[x:x+1],y)[0]
            actual_P.append((entry,nodes(K & ~dr)))
            if dr & K == K:
                actual_retained.append(entry)
    assert len(actual_retained) == sample[0] and len(actual_P)-len(actual_retained) == -sample[1]
    print("All positive upward endpoints as ((left label, window, length, degree), missing K nodes):", actual_P)
    if best_hit:
        print("Every K-maximal upward endpoint in I_w as (left label, window, length, degree):", maximal_neighbors)

for n in (7,8):
    scan(n)
```
