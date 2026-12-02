```python
from collections import Counter
from itertools import combinations, permutations, product
import numpy as np

def right_simple(v, s):
    a = list(v)
    if s == len(a):
        a[-1] = -a[-1]
    else:
        a[s-1], a[s] = a[s], a[s-1]
    return tuple(a)

def predicted_start(n, k, p, q):
    V = [-a if a in (p, q) else a for a in range(1, k+1)]
    h = sorted(V, key=lambda a: (a < 0, a)) + list(range(k+1, n+1))
    return tuple(-a for a in h)

def run(n):
    letters = tuple(range(1, n+1))
    signs = list(product((1, -1), repeat=n))
    W = [tuple(a*b for a, b in zip(v, m))
         for v in permutations(letters) for m in signs]
    idx = {v: i for i, v in enumerate(W)}
    N = len(W)
    R = np.array([[idx[right_simple(v, s)] for s in letters] for v in W],
                 dtype=np.int32)

    # Coxeter lengths by shortest paths using only the simple generators.
    e = idx[letters]
    ell = np.full(N, -1, dtype=np.int16)
    front = np.array([e], dtype=np.int32)
    ell[e] = 0
    height = 0
    while len(front):
        ns = np.unique(R[front])
        front = ns[ell[ns] < 0]
        height += 1
        ell[front] = height
    assert ell.min() == 0 and ell.max() == n*n

    # (i,j,a) exchanges i with a*j, and -i with -a*j.
    labels = [(i, i, -1) for i in letters] + [
        (i, j, a) for i, j in combinations(letters, 2) for a in (1, -1)]
    L = np.empty((n*n, N), dtype=np.int32)
    for r, (i, j, a) in enumerate(labels):
        f = {i: a*j, -i: -a*j, j: a*i, -j: -a*i}
        L[r] = [idx[tuple(f.get(b, b) for b in v)] for v in W]

    w0 = tuple(-a for a in letters)
    for k in range(2, n):
        w = idx[right_simple(w0, k)]
        top = int(ell[w])
        assert top == n*n-1
        # Construct the full interval I_w by the subword criterion.
        stripping = []
        z = w
        while z != e:
            s = int(np.flatnonzero(ell[R[z]] < ell[z])[0])
            stripping.append(s)
            z = R[z, s]
        inside = np.zeros(N, dtype=bool)
        inside[e] = True
        for s in reversed(stripping):
            inside |= inside[R[:, s]]
        deg = np.zeros(N, dtype=np.int16)
        for images in L:
            deg += inside[images]
        assert deg[inside].min() == top

        J = [s-1 for s in letters if s != k]
        maximal = (ell[R[:, J]] < ell[:, None]).all(axis=1)
        assert maximal[w]

        # Detect positivity anywhere above each vertex, independently of
        # the neighbor prediction and without restricting witnesses to M_J.
        above = inside & (deg > top)
        for h in range(top-1, -1, -1):
            ids = np.flatnonzero(inside & (ell == h))
            ns = L[:, ids]
            above[ids] |= (above[ns] & (ell[ns] == h+1)).any(axis=0)
        zero = inside & maximal & (deg == top)
        eligible = set(np.flatnonzero(zero & above))
        predicted = {idx[predicted_start(n, k, p, q)]: (p, q)
                     for p, q in combinations(range(1, k+1), 2)}
        if eligible != set(predicted):
            print("PROFILE MISMATCH", n, k,
                  "extra", [W[v] for v in sorted(eligible-set(predicted))[:5]],
                  "missing", [W[v] for v in sorted(set(predicted)-eligible)[:5]])
            return False

        gaps = Counter()
        for x, (p, q) in predicted.items():
            ns = L[:, x]
            up = inside[ns] & (ell[ns] > ell[x])
            pos = up & (deg[ns] > top)
            P = {labels[r] for r in np.flatnonzero(pos)}
            S = {labels[r] for r in np.flatnonzero(pos & maximal[ns])}
            expected = {(i, j, a) for i in (p, q)
                        for j in range(k+1, n+1) for a in (1, -1)}
            if P != expected or S != {(q, k+1, 1)} or not (deg[ns[pos]] == n*n).all():
                print("NEIGHBOR MISMATCH", n, k, p, q, W[x],
                      "unexpected", sorted(P-expected), "missing", sorted(expected-P),
                      "survivors", sorted(S), "positive degrees", sorted(set(deg[ns[pos]])))
                return False
            y = int(ns[labels.index((q, k+1, 1))])
            gaps[int(ell[y]-ell[x])] += 1
            if (n, k, p, q) in {(3, 2, 1, 2), (4, 3, 1, 2)}:
                print("CERTIFICATE", "w", W[w], "x", W[x], "lengths(x,w)", (int(ell[x]), top),
                      "d(x)", int(deg[x]), "all positive labels", sorted(P),
                      "all upward M_J neighbors (label,window,degree,gap)",
                      [(labels[r], W[ns[r]], int(deg[ns[r]]), int(ell[ns[r]]-ell[x]))
                       for r in np.flatnonzero(up & maximal[ns])])
        print("n,k", (n, k), "comparable maximal", int((inside & maximal).sum()),
              "zero", int(zero.sum()), "eligible", len(eligible),
              "P,S per eligible", (4*(n-k), 1), "survivor gaps", dict(gaps))
    return True

for n in range(3, 7):
    if not run(n):
        break
```
