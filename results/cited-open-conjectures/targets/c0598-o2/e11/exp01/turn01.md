```python
from pathlib import Path
from collections import Counter
import itertools, shutil
import networkx as nx

print("Local inputs:", [str(p) for p in itertools.islice(
    (p for p in Path(".").glob("**/*") if p.is_file() and len(p.parts) <= 4), 100)])
print("Available generators/compilers:", {s: shutil.which(s) for s in
      ("geng", "nauty-geng", "labelg", "nauty-labelg", "g++", "clang++")})

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def has_p6(A):
    def extend(i, avail, n):
        if n == 5:
            return bool(A[i] & avail)
        return any(extend(j, avail & ~A[i], n + 1) for j in bits(A[i] & avail))
    U = (1 << len(A)) - 1
    return any(extend(i, U ^ (1 << i), 1) for i in range(len(A)))

def one_mobile(A, K, start):
    # A stationary second cop guards the root, so the robber stays in K.
    N = [a | 1 << i for i, a in enumerate(A)]
    moves = [tuple(bits(a)) for a in N]
    W = [K & ~a for a in N]
    while True:
        reply = [sum(1 << r for r in bits(K) if N[r] & w) for w in W]
        T = W.copy()
        for i, dest in enumerate(moves):
            for j in dest:
                T[i] &= reply[j]
        if T == W:
            return W[start]
        W = T

# Regeneration route if the 29 graph encodings are not present:
# root the 14-vertex core at an internal maximum-degree vertex u.
# B = H-N_H[u]. At least one component K of B must resist a mobile
# cop while u is guarded. For d>=6 all possible B occur in the atlas.
atlas = nx.graph_atlas_g()
for d in range(6, 10):
    s = 13 - d
    out = Counter()
    for G in atlas:
        if len(G) != s:
            continue
        A = [sum(1 << j for j in G[i]) for i in range(s)]
        if max(map(int.bit_count, A)) > d or has_p6(A):
            continue
        for comp in nx.connected_components(G):
            K = sum(1 << i for i in comp)
            if len(comp) < 4 or not one_mobile(A, K, min(comp)):
                continue
            out["B,K"] += 1
            rows = []
            for X in range(1, 1 << s):
                if X.bit_count() >= d or any(A[i].bit_count() >= d for i in bits(X)):
                    continue
                # Last two vertices: x in N_H(u), then u.
                AX = [a | ((X >> i & 1) << s) for i, a in enumerate(A)] + [
                    X | (1 << (s + 1)), 1 << s]
                if not has_p6(AX) and one_mobile(AX, K, s + 1):
                    rows.append(X)
            if rows:
                out["B,K with a row"] += 1
                out["allowed rows"] += len(rows)
                out["max rows per B,K"] = max(out["max rows per B,K"], len(rows))
            if any(X & K for X in rows):
                out["B,K with a row touching K"] += 1
    print("internal degree", d, dict(out), flush=True)
```
