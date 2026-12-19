```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from pathlib import Path
from importlib.util import find_spec
from shutil import which
import networkx as nx

print("Local core data:", sorted(str(p) for p in Path(".").glob("*")
      if p.is_file() and (p.suffix in (".g6", ".s6", ".gz") or "core" in p.name.lower()))[:100])
print("Enumeration tools:", {s: which(s) for s in ("geng", "nauty-geng", "labelg", "g++")})
print("Canonical labeling modules:", {s: find_spec(s) is not None
                                      for s in ("igraph", "pynauty", "rdkit")})

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def paths(A, length):
    def go(t, end, available):
        if len(t) == length:
            yield t
        else:
            for j in bits(A[end] & available):
                yield from go(t + (j,), j, available & ~A[end] & ~(1 << j))
    for i in range(len(A)):
        yield from go((i,), i, ((1 << len(A)) - 1) ^ (1 << i))

def extend(A, X):
    b = 1 << len(A)
    return tuple(a | (b if X >> i & 1 else 0) for i, a in enumerate(A)) + (X,)

def p6free(A):
    return next(paths(A, 6), None) is None

def evasion(A, h, k):
    n = len(A)
    F = (1 << h) - 1
    N = [a | 1 << i for i, a in enumerate(A)]
    C = list(combinations_with_replacement(range(n), k))
    index = {c: i for i, c in enumerate(C)}
    moves = []
    S = []
    for c in C:
        cover = 0
        for i in c:
            cover |= N[i]
        S.append(F & ~cover)
        moves.append({index[tuple(sorted(d))] for d in product(*(bits(N[i]) for i in c))})
    @lru_cache(None)
    def dilate(z):
        if not z:
            return 0
        b = z & -z
        return (N[b.bit_length()-1] & F) | dilate(z ^ b)
    while True:
        T = []
        D = [dilate(z) for z in S]
        for z, ds in zip(S, moves):
            for j in ds:
                z &= D[j]
                if not z:
                    break
            T.append(z)
        if T == S:
            return T
        S = T

def singles(A, d):
    h = len(A)
    Q = {(1 << i, (1 << j) | (1 << k) | (1 << l)) for i,j,k,l in paths(A, 4)}
    U = sum(1 << i for i,a in enumerate(A) if a.bit_count() < d)
    hist = [U.bit_count()]
    while True:
        bad = 0
        for b,t in Q:
            if not t & U:
                bad |= b
        if not U & bad:
            break
        U &= ~bad
        hist.append(U.bit_count())
    num = Counter()
    ok = []
    X = U
    while X:
        if X.bit_count() < d:
            num["after_U"] += 1
            if all(not (X & b) or X & t for b,t in Q):
                num["endpoint_ok"] += 1
                B = extend(extend(A, X), 1 << h)
                if p6free(B):
                    num["single_P6_free"] += 1
                    if all(evasion(B, h, 2)):
                        ok.append(X)
        X = (X-1) & U
    return hist, dict(num), sorted(ok)

def pack(A, d, masks):
    h = len(A)
    cap = tuple(d-a.bit_count() for a in A)
    L = len(masks)
    B = extend(A, 0)  # vertex h is v
    pair = {}
    counts = Counter()
    for i,j in combinations_with_replacement(range(L), 2):
        X,Y = masks[i],masks[j]
        if any(cap[t] < 2 for t in bits(X & Y)):
            pair[i,j] = ()
            continue
        B1 = extend(B, X | 1 << h)
        pair[i,j] = tuple(e for e in (0,1)
            if max(X.bit_count(), Y.bit_count())+1+e <= d
            and p6free(extend(B1, Y | 1 << h | e << (h+1))))
    counts["pairs_allow_none_or_edge"] = sum(bool(es) for es in pair.values())
    counts["pairs_force_edge"] = sum(es == (1,) for es in pair.values())
    sizes = Counter()
    def dfs(B, chosen, caps):
        s = len(chosen)
        sizes[s] += 1
        if s == d:
            S = evasion(B, len(B), 3)
            if all(S):
                G = nx.Graph()
                G.add_nodes_from(range(len(B)))
                G.add_edges_from((i,j) for i,a in enumerate(B) for j in bits(a) if j<i)
                sixes = sum(nx.is_isomorphic(G.subgraph(t), nx.path_graph(6))
                            for t in combinations(G,6))
                print("CANDIDATE", nx.to_graph6_bytes(G,header=False).strip().decode(),
                      "induced P6 subsets", sixes, "safe states",
                      sum(z.bit_count() for z in S), "openings", len(S), flush=True)
            return
        for j in range(chosen[-1] if chosen else 0, L):
            X = masks[j]
            if any(not caps[t] for t in bits(X)):
                continue
            opts = [pair[i,j] for i in chosen]
            if not all(opts):
                continue
            caps1 = tuple(c - ((X >> t) & 1) for t,c in enumerate(caps))
            for es in product(*opts):
                if 1+X.bit_count()+sum(es)>d:
                    continue
                if any(e and B[h+1+t].bit_count() >= d for t,e in enumerate(es)):
                    continue
                N = X | 1 << h | sum(e << (h+1+t) for t,e in enumerate(es))
                B1 = extend(B, N)
                if s < 2 or p6free(B1):
                    dfs(B1, chosen+(j,), caps1)
    dfs(B, (), cap)
    return dict(counts), dict(sorted(sizes.items()))

for code in ("M@Q?wxdXdQtSsTsi?", "M??HiidpbpvIugyo?"):
    G = nx.from_graph6_bytes(code.encode())
    A = tuple(sum(1 << j for j in G[i]) for i in range(len(G)))
    assert p6free(A) and all(evasion(A,len(A),2))
    for d in (7,8):
        hist,counts,M = singles(A,d)
        if d == 7:
            assert M == ({"M@Q?wxdXdQtSsTsi?":[199,793,3114,5440,10880,12340],
                          "M??HiidpbpvIugyo?":[15392,15408]}[code])
        print(code, "d",d,"U sizes",hist,counts,"confined survivors",M,flush=True)
        print("packing",pack(A,d,M),flush=True)
```
