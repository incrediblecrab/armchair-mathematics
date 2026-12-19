```python
from itertools import permutations, product, combinations
from collections import Counter
import numpy as np

def search(n):
    pairs = list(combinations(range(n), 2))
    labels = [(i, j, a) for i, j in pairs for a in (1, -1)]
    simple = [(0, 1, -1)] + [(i, i+1, 1) for i in range(n-1)]
    def move(u, label):
        i, j, a = label
        v = list(u)
        v[i], v[j] = a*u[j], a*u[i]
        return tuple(v)

    signs = [s for s in product((1, -1), repeat=n) if s.count(-1) % 2 == 0]
    W = [tuple(a*b for a, b in zip(p, s))
         for p in permutations(range(1, n+1)) for s in signs]
    idx = {u:i for i,u in enumerate(W)}
    N = len(W)
    e = idx[tuple(range(1, n+1))]
    L = np.array([sum((u[i] > u[j]) + (u[i]+u[j] < 0) for i,j in pairs)
                  for u in W], dtype=np.int16)
    S = np.array([[idx[move(u,s)] for u in W] for s in simple], dtype=np.int32)
    assert np.all(np.abs(L[S]-L) == 1)
    D = sum((L[row] < L).astype(np.int32) << k for k,row in enumerate(S))
    J = [0] + list(range(1, n, 2))
    jm = sum(1 << k for k in J)
    M = np.flatnonzero((D & jm) == jm)
    h = len(M)
    assert h == {5:240, 6:1440}[n]
    lift = np.arange(N)
    for k in J:  # These generators commute.
        v = S[k,lift]
        lift = np.where(L[v] > L[lift], v, lift)
    rank = np.full(N, -1, dtype=np.int32)
    rank[M] = np.arange(h)
    lift = rank[lift]
    assert np.all(lift >= 0) and np.array_equal(lift[M], np.arange(h))

    def ideal(w):
        red = []
        u = int(w)
        while u != e:
            d = int(D[u])
            k = (d & -d).bit_length()-1
            red.append(k)
            u = int(S[k,u])
        assert len(red) == L[w]
        b = np.zeros(N, dtype=bool)
        b[e] = True
        for k in reversed(red):
            b |= b[S[k]]
        return b

    low = np.empty((h,h), dtype=bool)  # low[w,x] means x <= w
    for wi,w in enumerate(M):
        b = ideal(w)
        low[wi] = b[M]
        assert np.array_equal(b, low[wi,lift])
    R = np.array([[idx[move(W[x],t)] for t in labels] for x in M], dtype=np.int32)
    RL = lift[R]
    up = L[R] > L[M,None]
    assert np.all((~up).sum(axis=1) == L[M])
    rd = D[R]
    neg = np.array([a == -1 for i,j,a in labels])
    stats, jhist, chist, fork = Counter(), Counter(), Counter(), Counter()
    best = None
    for wi,w in enumerate(M):
        inc = low[wi]
        degree = inc[RL].sum(axis=1)
        assert np.all(degree[inc] >= L[w]) and degree[wi] == L[w]
        zero = inc & (degree == L[w])
        pos = inc & (degree > L[w])
        # Every witness lifts above itself with the same degree: the ideal
        # is right-W_J-stable and right multiplication preserves left labels.
        need = zero & low[pos].any(axis=0)
        stats['comparable'] += int(inc.sum())
        stats['zero'] += int(zero.sum())
        stats['need'] += int(need.sum())
        for xi in np.flatnonzero(need):
            x = M[xi]
            C = int(D[x] & D[w])
            p = up[xi] & pos[RL[xi]]
            lost = C & ~rd[xi]
            keepC = p & (lost == 0)
            nj = int((p & ((lost & jm) == 0)).sum())
            nc = int(keepC.sum())
            jhist[nj] += 1
            chist[nc] += 1
            f = lost & 3  # bit 0 = r, bit 1 = s1
            for k in np.flatnonzero(p):
                fork[('negated' if neg[k] else 'ordinary', int(f[k]))] += 1
            separate = bool((p & (f == 1)).any() and (p & (f == 2)).any())
            stats['some_J_blocked'] += int(p.sum() > nj)
            stats['some_C_blocked'] += int(p.sum() > nc)
            stats['separate_fork_losses'] += int(separate)
            stats['C_stricter_than_J'] += int(C != jm)
            stats['C_removes_a_J_detector'] += int(nj > nc)
            stats['C_singleton_detector'] += int(nc == 1)
            stats['no_C_cover_detector'] += int(not (keepC & (L[R[xi]] == L[x]+1)).any())
            score = (nc == 0, nj == 0, separate, nc == 1, nj > nc,
                     int((p & (f != 0)).sum()), int(p.sum())-nc, -int(L[w]))
            if best is None or score > best[0]:
                best = (score, wi, xi)
    print("D", n, "tops", h, "counts", dict(stats), flush=True)
    print("detectors per interval (J,C):", sorted(jhist.items()), sorted(chist.items()))
    print("positive upward incidences by position-swap kind and missing fork mask:",
          sorted(fork.items()), flush=True)

    if best is None:
        return
    _, wi, xi = best
    w, x = int(M[wi]), int(M[xi])
    b = ideal(w)
    C = int(D[w] & D[x])
    degree = low[wi,RL].sum(axis=1)
    witnesses = np.flatnonzero(low[wi] & low[:,xi] & (degree > L[w]))
    z = int(M[max(witnesses, key=lambda a:
                  ((D[M[a]] & C) == C, M[a] not in R[xi], -int(L[M[a]])))])
    def direct(u):
        return sum(int(b[idx[move(W[u],t)]]) for t in labels)
    print("example C bits (0=r):", [k for k in range(n) if C >> k & 1])
    print("x,w,z (window,length,full degree):",
          [(W[u],int(L[u]),direct(u)) for u in (x,w,z)])
    print("literal C-up neighbors, and blocked positive images;"
          " format (positions 1-based,sign,window,length,degree,missing C bits)")
    for k, (i,j,a) in enumerate(labels):
        y = int(R[xi,k])
        if not (up[xi,k] and b[y]):
            continue
        d = direct(y)
        assert d == degree[RL[xi,k]]
        missing = [g for g in range(n) if (C & ~int(D[y])) >> g & 1]
        if not missing or d > L[w]:
            print((i+1,j+1,a,W[y],int(L[y]),d,missing))
    print(flush=True)

for n in (5,6):
    search(n)
```
