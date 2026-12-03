```python
from itertools import combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, prod
from time import monotonic
import base64, zlib
import numpy as np
import networkx as nx

# Complementing every set and swapping the two sides of each split exchanges
# 30 and 32. The only remaining optimal split-size multiset is thus (30,30,30).
bits = (1, 2, 4)
B = np.array([[int(bool(j & b)) for b in bits] for j in range(1, 7)], dtype=np.int16)
P = sum(comb(30, x) for x in range(21, 31)) * sum(comb(32, y) for y in range(11))
perms = [[sum(1 << p[i] for i in range(3) if j & (1 << i)) for j in range(1, 7)]
         for p in permutations(range(3))]

def types():
    for k in range(7):
        for mixed in combinations_with_replacement(range(1, 7), k):
            u = tuple(mixed.count(j) for j in range(1, 7))
            s = [sum(bool(j & b) for j in mixed) for b in bits]
            if len(set(s)) != 1 or any(u > tuple(u[j-1] for j in p) for p in perms):
                continue
            h = 30-s[0]
            yield (62-k-h, *u, h)

def ids(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def graph(d):
    g, h = d[0], d[7]
    s = np.array(d[1:7], dtype=np.int16)
    T = np.array(list(product(*(range(int(v)+1) for v in s))), dtype=np.int16)
    X, V = 21-T@B, 22-(s-T)@(1-B)
    assert 2*X.min() >= h and 2*V.min() >= g
    Z = T[:, None, :] + T[None, :, :] - s
    RX = h+12-np.maximum(Z, 0).sum(axis=2)
    RV = g+12-np.maximum(-Z, 0).sum(axis=2)
    cx = (RX-X.min(axis=1)[None, :]).max(axis=1)
    cv = (RV-V.min(axis=1)[None, :]).max(axis=1)
    cells = defaultdict(list)
    for i, t0 in enumerate(T):
        t = tuple(map(int, t0))
        for x in range(int(X[i].min()), h+1):
            for v in range(int(V[i].min()), g+1):
                tag = sum(b for j, b in enumerate(bits) if x >= X[i,j] and v >= V[i,j])
                if tag:
                    cells[i, min(x, int(cx[i])), min(v, int(cv[i])), tag].append((g-v, *t, x))
    keys = list(cells)
    idx = np.array([key[0] for key in keys])
    rx, rv = RX[np.ix_(idx, idx)], RV[np.ix_(idx, idx)]
    def conflict(ext):
        x = np.array([ext(a[7] for a in cells[key]) for key in keys])
        v = np.array([ext(g-a[0] for a in cells[key]) for key in keys])
        return (x[:,None]+x < rx) | (v[:,None]+v < rv)
    adj = conflict(min)
    assert np.array_equal(adj, conflict(max))
    tags0 = np.array([key[-1] for key in keys])
    assert not np.any(adj & ((tags0[:,None] & tags0) != 0))
    twins = defaultdict(list)
    for i, key in enumerate(keys):
        twins[key[-1], adj[i].tobytes()].append(i)
    groups = list(twins.values())
    rep = [group[0] for group in groups]
    tag = [int(tags0[i]) for i in rep]
    N = [int.from_bytes(np.packbits(row, bitorder="little").tobytes(), "little")
         for row in adj[np.ix_(rep, rep)]]
    rows = [[a for i in group for a in cells[keys[i]]] for group in groups]
    wt = [sum(prod(comb(e, v) for e, v in zip(d, a)) for a in group) for group in rows]
    assert all(sum(w for m, w in zip(tag, wt) if m & b) == P for b in bits)
    return rows, tag, N, wt

def solve(d):
    rows, tag, N, wt = graph(d)
    n = len(wt)
    full = (1 << n)-1
    c = min(bits, key=tag.count)
    a, b = [v for v in bits if v != c]
    C0 = sum(1 << i for i in range(n) if tag[i] == c)
    L0 = sum(1 << i for i in range(n) if tag[i] & a)
    R0 = full ^ (L0 | C0)
    assert all(tag[i] & b for i in ids(R0))
    @lru_cache(maxsize=16384)
    def weight(m):
        return sum(wt[i] for i in ids(m))
    @lru_cache(maxsize=2048)
    def bip(L, R):
        if not L or not R:
            return L | R
        G = nx.DiGraph()
        G.add_nodes_from((n, n+1))
        inf = weight(L | R)+1
        for i in ids(L):
            G.add_edge(n, i, capacity=wt[i])
            for j in ids(R & N[i]):
                G.add_edge(i, j, capacity=inf)
        for j in ids(R):
            G.add_edge(j, n+1, capacity=wt[j])
        cut, (S, D) = nx.minimum_cut(G, n, n+1, flow_func=nx.algorithms.flow.preflow_push)
        H = sum(1 << i for i in ids(L) if i in S) | sum(1 << j for j in ids(R) if j in D)
        assert weight(H)+cut == inf-1
        return H

    best, sol, nodes = P, L0, 0
    deadline = monotonic()+30
    def visit(active, fixed, val):
        nonlocal best, sol, nodes
        nodes += 1
        if nodes % 32 == 0 and monotonic() > deadline:
            raise TimeoutError
        if val+weight(active) <= best:
            return
        L, R, C = L0 & active, R0 & active, C0 & active
        for i in ids(C):
            if not N[i] & L:
                L |= 1 << i
            elif not N[i] & R:
                R |= 1 << i
            else:
                continue
            C ^= 1 << i
        H = bip(L, R)
        bound = val+weight(H)+weight(C)
        if bound <= best:
            return
        F = H | sum(1 << i for i in ids(C) if not N[i] & H)
        if val+weight(F) > best:
            best, sol = val+weight(F), fixed | F
        if bound <= best:
            return
        nb = {i: N[i] & active for i in ids(C)}
        def score(i):
            lo = sum(not (v & ~nb[i]) for v in nb.values())
            hi = sum(not (nb[i] & ~v) for v in nb.values())
            return min(lo, hi), lo+hi, wt[i]
        i = max((i for i in nb if N[i] & H), key=score)
        take = sum(1 << j for j,v in nb.items() if not (v & ~nb[i]))
        drop = sum(1 << j for j,v in nb.items() if not (nb[i] & ~v))
        visit(active & ~(take | nb[i]), fixed | take, val+weight(take))
        visit(active & ~drop, fixed, val)
    try:
        visit(full, 0, 0)
        status = "EXACT"
    except TimeoutError:
        status = "OPEN"
    assert weight(sol) == best and all(not N[i] & sol for i in ids(sol))
    print(d, status, "weight", best, "gain", best-P, "vertices", n, "nodes", nodes, flush=True)
    if best > P:
        chosen = sorted(a for i in ids(sol) for a in rows[i])
        arr = np.array(chosen, dtype=np.int16)
        mi = mz = 62
        for k in range(0, len(arr), 32):
            z = arr[k:k+32,None,:]+arr[None,:,:]-np.array(d, dtype=np.int16)
            mi = min(mi, int(np.maximum(z,0).sum(axis=2).min()))
            mz = min(mz, int(np.maximum(-z,0).sum(axis=2).min()))
        exact = sum(prod(comb(e,x) for e,x in zip(d,row)) for row in chosen)
        assert exact == best and mi >= 12 and mz >= 12
        print("CERTIFICATE:", d, exact, mi, 62-mz, len(chosen),
              base64.b85encode(zlib.compress(arr.astype('uint8').tobytes())).decode(), flush=True)
    return best > P

D = list(types())
print("P", P, "all-30 types by moving coordinates", sorted(Counter(sum(d[1:7]) for d in D).items()), flush=True)
for d in D:
    if solve(d):
        break
```
