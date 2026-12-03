```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def bm(xs):
    return sum(1 << x for x in xs)

def common(A, C):
    m = (1 << len(A)) - 1
    for i in C:
        m &= A[i]
    return m

# Vertices 0..5 are D, 6 is v, and 7..13 are U.
# Relax only the unknown edges inside U, initially treating all as possible.
def screen(D, Q, masks, d, z):
    S = 26 - 2*d - z                  # total excess over degree six in U
    cap = 20 - d - z                   # upper bound on |E(G[U])|
    U = 127 << 7
    A = [x | 64 for x in D] + [63] + [
        m | (U ^ (1 << i)) for i, m in enumerate(masks, 7)
    ]
    for i, m in enumerate(masks, 7):
        for j in bits(m):
            A[j] |= 1 << i

    # If vu cannot have both endpoints on the path, u must be a center.
    viable = [q for q in Q if common(A, bits(q)).bit_count() >= 6
              and all(A[j].bit_count() >= 9 for j in bits(q))]
    L = [0 if any(m & q == q for q in viable) else 2 for m in masks]
    if sum(L) > S:
        return 0
    F = [0]*7                         # forced edges inside U

    def possible(x, y):
        # Necessary test for a witness using xy in G+xy.
        X, Y = 1 << x, 1 << y
        oldx, oldy = A[x], A[y]
        A[x] |= Y
        A[y] |= X
        endpoints = X | Y
        inside = x >= 7 and y >= 7
        slack = S - sum(L)
        eligible = []
        for h in bits((A[x] & A[y]) | endpoints):
            at_end = int(h == x or h == y)
            if h < 7:
                if A[h].bit_count() >= 9:
                    eligible.append(h)
            elif max(0, 3-at_end-L[h-7]) <= slack:
                eligible.append(h)
        ok = False
        for C in combinations(eligible, 4):
            cm = bm(C)
            if any((A[h] | (1 << h)) & cm != cm for h in C):
                continue
            P = common(A, C)
            if P.bit_count() < 6 or endpoints & ~(cm | P):
                continue
            r = (cm & U).bit_count()
            # At least p vertices of the six-vertex path lie in U.
            p = max(0, 6-(P & 127).bit_count(),
                    (endpoints & P & U).bit_count())
            # Edges in U required by the centers and the path.
            if r*(r-1)//2 + r*p + max(0, 2*p-7) > cap + int(inside):
                continue
            need = 0
            for h in C:
                if h >= 7:
                    i = h-7
                    end = int(h == x or h == y)
                    extra = max(3-end, masks[i].bit_count()+r-1+p-6
                                - int(inside)*end)
                    need += max(0, extra-L[i])
            if need <= slack:
                ok = True
                break
        A[x], A[y] = oldx, oldy
        return ok

    fixed = [(x,y) for x in range(7) for y in range(x+1,14)
             if not (A[x] >> y & 1)]
    while True:
        if not all(possible(x,y) for x,y in fixed):
            return 1
        changed = False
        for i,j in combinations(range(7), 2):
            if F[i] >> j & 1 or possible(7+i,7+j):
                continue
            # If it cannot be saturated when missing, ij must be present.
            F[i] |= 1 << j
            F[j] |= 1 << i
            for t in (i,j):
                L[t] = max(L[t], masks[t].bit_count()+F[t].bit_count()-6)
            if sum(L) > S or sum(f.bit_count() for f in F) > 2*cap:
                return 2
            changed = True
        if not changed:
            return 3

total = Counter()
relevant = Counter()
for idx, H in enumerate(nx.graph_atlas_g()):
    if len(H) != 6:
        continue
    total["six-vertex types"] += 1
    d = H.number_of_edges()
    D = [bm(H[i]) for i in range(6)]
    Q = [q for q in range(64) if q.bit_count() == 4 and
         all((D[i] | (1 << i)) & q == q for i in bits(q))]
    if 2*d > 26 or len(Q) < 2:
        continue
    relevant[d] += 1
    M = [m for m in range(64) if any(m & q == q for q in Q)]
    aut = []
    for perm in nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter():
        aut.append({m: bm(perm[i] for i in bits(m)) for m in M})
    seen = set()
    counts = Counter()
    for a in combinations_with_replacement(M, 7):
        z = sum(m.bit_count() for m in a)-28
        if 2*d+z > 26 or any(all(m&q == q for m in a) for q in Q):
            continue
        deg = [1+D[i].bit_count()+sum(m >> i & 1 for m in a) for i in range(6)]
        # A universal vertex forces >=13+sat(13,K3 join P6)=55 edges
        # by Proposition 2.4 and Theorem 1.2.
        if min(deg) < 6 or max(deg) == 13:
            continue
        counts["cut profiles"] += 1
        if a in seen:
            continue
        seen.update(tuple(sorted(p[m] for m in a)) for p in aut)
        counts["cut orbits"] += 1
        stage = screen(D,Q,a,d,z)
        counts[("vu rejected","fixed rejected","forced rejected","survived")[stage]] += 1
    print(idx, "d", d, "K4s", len(Q), dict(counts), flush=True)
    total.update(counts)
print("D types after edge/clique bounds:", sorted(relevant.items()))
print("TOTAL", dict(total))
```
