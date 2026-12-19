```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import isqrt
import networkx as nx
import sympy as sp

V = [tuple(i for i in range(9) if x >> i & 1) for x in range(512)]

def connected(A):
    seen = 1
    while True:
        t = seen
        for v in V[seen]:
            t |= A[v]
        if t == seen:
            return seen == (1 << len(A)) - 1
        seen = t

def canonical(A):
    # Ordered partition refinement and individualization; only actual twins
    # are skipped. The leaf code records the entire adjacency matrix.
    def twins(v, w):
        return not ((A[v] ^ A[w]) & ~((1 << v) | (1 << w)))

    def visit(P):
        while True:
            Q = []
            for c in P:
                if c & (c - 1) == 0:
                    Q.append(c)
                    continue
                groups = {}
                for v in V[c]:
                    k = tuple((A[v] & x).bit_count() for x in P)
                    groups[k] = groups.get(k, 0) | (1 << v)
                Q.extend(groups[k] for k in sorted(groups))
            if len(Q) == len(P):
                break
            P = Q
        choices = [(len(V[c]), i, c) for i, c in enumerate(P)
                   if any(not twins(V[c][0], v) for v in V[c][1:])]
        if not choices:
            order = [v for c in P for v in V[c]]
            code = 0
            for i, v in enumerate(order):
                for w in order[:i]:
                    code = (code << 1) | ((A[v] >> w) & 1)
            return code
        _, i, c = min(choices)
        reps = []
        for v in V[c]:
            if not any(twins(v, w) for w in reps):
                reps.append(v)
        return min(visit(P[:i] + [1 << v, c ^ (1 << v)] + P[i+1:])
                   for v in reps)
    return visit([(1 << len(A)) - 1])

def extend(parents, n, lo, hi, require_connected):
    # Delete a minimum-degree vertex in reverse. Parents may be disconnected.
    seen = set()
    for A in parents:
        deg = [a.bit_count() for a in A]
        m = sum(deg) // 2
        for d in range(max(int(require_connected), lo-m),
                       min(n-1, hi-m, (2*hi)//n) + 1):
            if min(deg) + 1 < d:
                continue
            mandatory = {v for v, dv in enumerate(deg) if dv < d}
            if len(mandatory) > d:
                continue
            for extra in combinations(sorted(set(range(n-1))-mandatory),
                                      d-len(mandatory)):
                nbr = mandatory.union(extra)
                B = tuple(a | ((1 << (n-1)) if v in nbr else 0)
                          for v, a in enumerate(A)) + (sum(1 << v for v in nbr),)
                if require_connected and not connected(B):
                    continue
                key = canonical(B)
                if key not in seen:
                    seen.add(key)
                    yield B

def tree_chords(A):
    tree, chords = [], []
    root = list(range(len(A)))
    def find(v):
        while root[v] != v:
            v = root[v]
        return v
    for v, a in enumerate(A):
        for w in V[a]:
            if v < w:
                x, y = find(v), find(w)
                if x != y:
                    root[x] = y
                    tree.append((v, w))
                else:
                    chords.append((v, w))
    assert len(tree) == len(A)-1
    return tree, chords

@lru_cache(None)
def lanes(n, beta):
    signs = range(1, 1 << beta)
    starts = sum(1 << ((s-1)*n) for s in signs)
    masks = [sum(((1 << n)-1) << ((s-1)*n) for s in signs if s >> j & 1)
             for j in range(beta)]
    return starts, masks

def radii(n, tree, chords):
    # A bit identifies (signing, source vertex on sheet zero). Propagate
    # all these BFS balls simultaneously, separately on the two sheets.
    starts, masks = lanes(n, len(chords))
    z, o = [starts << v for v in range(n)], [0]*n
    hist = Counter()
    prev = 0
    for r in range(1, 2*n):
        zz, oo = z.copy(), o.copy()
        for u, v in tree:
            zz[u] |= z[v]; oo[u] |= o[v]
            zz[v] |= z[u]; oo[v] |= o[u]
        for (u, v), mask in zip(chords, masks):
            du, dv = (z[u]^o[u]) & mask, (z[v]^o[v]) & mask
            zz[u] |= z[v]^dv; oo[u] |= o[v]^dv
            zz[v] |= z[u]^du; oo[v] |= o[u]^du
        z, o = zz, oo
        done = z[0]
        for x in z[1:] + o:
            done &= x
        if not done:
            continue
        centers = done
        for i in range(1, n):
            centers |= done >> i
        centers &= starts
        new = centers & ~prev
        if new:
            hist[r] = new.bit_count()
        if centers == starts:
            sign = ((new & -new).bit_length()-1)//n + 1
            assert sum(hist.values()) == (1 << len(chords))-1
            return hist, r, sign
        prev = centers
    raise AssertionError("disconnected cover")

scale = 10**30
weight = {p: isqrt(4*scale**2//p) for p in range(1, 65)}

def cost(A):
    tree, chords = tree_chords(A)
    return Counter(A[u].bit_count()*A[v].bit_count() for u,v in tree+chords)

def radical(A, r):
    return sum(2*c/sp.sqrt(p) for p,c in cost(A).items()) - r

def certificate(A, r, sign):
    n = len(A)
    tree, chords = tree_chords(A)
    neg = [e for j,e in enumerate(chords) if sign >> j & 1]
    G = nx.Graph()
    for u,v in tree+chords:
        for i in (0,1):
            G.add_edge(u+i*n, v+(i ^ int((u,v) in neg))*n)
    ecc = nx.eccentricity(G)
    assert min(ecc.values()) == r and all(ecc[i] == ecc[i+n] for i in range(n))
    return dict(edges=sorted(tree+chords), negative=neg, ecc=[ecc[i] for i in range(n)],
                base_degree_products=dict(sorted(cost(A).items())))

def run(graphs, n):
    rows, hists, variable, outcomes = defaultdict(list), defaultdict(Counter), Counter(), Counter()
    for A in graphs:
        ds = [x.bit_count() for x in A]
        m = sum(ds)//2
        b = m-n+1
        if b not in (3,4,5) or min(ds) == max(ds) or not connected(A):
            continue
        tree, chords = tree_chords(A)
        h, r, s = radii(n, tree, chords)
        hists[b].update(h)
        variable[b] += len(h) > 1
        # The true scaled gap is in [L,L+m]; these are integer bounds.
        L = sum(weight[ds[u]*ds[v]] for u,v in tree+chords) - r*scale
        sg = 1 if L > 0 else -1 if L+m < 0 else int(sp.sign(radical(A,r)))
        outcomes[b,sg] += 1
        rows[b].append((L,A,r,s))
    for b in sorted(rows):
        m = n-1+b
        cutoff = min(row[0] for row in rows[b]) + m
        close = [(radical(A,r),A,r,s) for L,A,r,s in rows[b] if L <= cutoff]
        best = close[0]
        for x in close[1:]:
            if int(sp.sign(x[0]-best[0])) < 0:
                best = x
        gap,A,r,s = best
        print("n,beta", (n,b), "bases", len(rows[b]), "signings", sum(hists[b].values()),
              "radius_hist", dict(sorted(hists[b].items())), "bases_varying_radius", variable[b],
              "bases_negative_zero_positive", [outcomes[b,i] for i in (-1,0,1)],
              "exact_min_gap", gap, "max_radius_on_witness", r, flush=True)
        print("witness", certificate(A,r,s), flush=True)

A7 = [tuple(sum(1 << w for w in G[v]) for v in range(7))
      for G in nx.graph_atlas_g() if len(G) == 7]
assert len(A7) == 1044
run(A7, 7)
# At order 9 the requested edge counts are 11..13, so minimum degree
# is 1 or 2. Deleting that vertex leaves 9..12 edges on eight vertices.
A8 = list(extend(A7, 8, 9, 12, False))
run(A8, 8)
run(extend(A8, 9, 11, 13, True), 9)
```
