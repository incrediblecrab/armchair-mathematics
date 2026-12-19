```python
from functools import cache, reduce
from itertools import combinations
from operator import or_
from fractions import Fraction
import numpy as np

N = 29
B0 = sum(1 << x for x in (0, 1, 4, 6))

@cache
def copies(B):
    return tuple(((B << t) | (B >> (N-t))) & ((1 << N)-1) for t in range(N))

def union(xs):
    return reduce(or_, xs, 0)

def minimal(xs):
    out = []
    for x in sorted(set(xs), key=lambda x: (x.bit_count(), x)):
        if not any(y & x == y for y in out):
            out.append(x)
    return out

@cache
def singleton(B, u):
    g = (1 << (N-u.bit_count())) - (1 << (N-(B|u).bit_count()))
    if not g:
        return 0, 0
    # Inclusion-exclusion for avoiding every translate contained in u,
    # conditional on the principal coordinates already being present.
    coeff = {0: 1}
    for e in minimal(t & ~B for t in copies(B) if t & u == t):
        for x, a in list(coeff.items()):
            y = x | e
            coeff[y] = coeff.get(y, 0) - a
            if not coeff[y]:
                del coeff[y]
    ell = sum(a << (N-B.bit_count()-x.bit_count()) for x, a in coeff.items())
    return g, ell

def exact(B, U, codes, label, detail=False):
    m = len(U)
    P = 1 << (N-B.bit_count())
    edges, owners = [], []
    for t in copies(B):
        w = sum(1 << i for i, u in enumerate(U) if t & u == t)
        if w:
            edges.append(t & ~B)
            owners.append(w)
    active = union(edges)
    coords = [i for i in range(N) if active >> i & 1]
    d = len(coords)
    edges = [sum(((e >> i) & 1) << j for j, i in enumerate(coords)) for e in edges]

    # Each half-trace records which translates it permits. Their bitwise
    # intersection gives exactly the translates present in the full trace.
    def half(start, size):
        v = np.arange(1 << size, dtype=np.uint32)
        h = np.zeros_like(v)
        for j, e in enumerate(edges):
            need = (e >> start) & ((1 << size)-1)
            h[(v & need) == need] |= np.uint32(1 << j)
        return np.unique(h, return_counts=True)

    lo, lc = half(0, d//2)
    hi, hc = half(d//2, d-d//2)
    tables = []
    for j in range(0, len(edges), 8):
        tab = [0]*256
        for s in range(1, 256):
            b = s & -s
            i = j + b.bit_length()-1
            tab[s] = tab[s ^ b] | (owners[i] if i < len(owners) else 0)
        tables.append(np.array(tab, dtype=np.uint16))
    keep = np.zeros(1 << m, dtype=np.int64)
    for k in range(0, len(hi), 32):
        h = hi[k:k+32, None] & lo
        ok = np.zeros(h.shape, dtype=np.uint16)
        for j, tab in enumerate(tables):
            ok |= tab[(h >> (8*j)) & 255]
        np.add.at(keep, ok.ravel(), (hc[k:k+32, None] * lc).ravel())
    keep <<= N-B.bit_count()-d
    assert int(keep.sum()) == P

    gain = np.zeros(1 << m, dtype=np.int64)
    joins = [0]*(1 << m)
    for s in range(1, 1 << m):
        b = s & -s
        x = joins[s] = joins[s ^ b] | U[b.bit_length()-1]
        a = (1 << (N-x.bit_count())) - (1 << (N-(x|B).bit_count()))
        gain[s] = a if s.bit_count() & 1 else -a
    for i in range(m):
        k = 1 << i
        a = gain.reshape(-1, 2*k)
        a[:, k:] += a[:, :k]
        a = keep.reshape(-1, 2*k)
        a[:, :k] += a[:, k:]
    loss = P-keep
    for i, u in enumerate(U):
        assert (int(gain[1 << i]), int(loss[1 << i])) == singleton(B, u)

    def row(s):
        return (int(gain[s]-loss[s]), int(gain[s]), int(loss[s]), s)
    rows = [row(s) for s in codes]
    active_rows = [r for r in rows if r[1]]
    print(label, "codes/positive-gain/ties/strict-wins",
          (len(rows), len(active_rows), sum(r[0] == 0 for r in rows),
           sum(r[0] > 0 for r in rows)),
          "best outsider trade (net,g,loss,code-mask)", max(active_rows, default=None),
          flush=True)
    if detail:
        print("best by number of words:",
              [max((r for r in rows if r[3].bit_count() == k), default=None)
               for k in range(9)], flush=True)
    if active_rows and max(active_rows)[0] > 0:
        net, g, ell, s = max(active_rows)
        chosen = [u for i, u in enumerate(U) if s >> i & 1]
        pmins = [B]
        for u in chosen:
            pmins = minimal(p | t for p in pmins for t in copies(B) if t & u == t)
        mins = minimal(chosen + pmins)
        def witness(x, y):
            return next(t for t, b in enumerate(copies(B)) if x & y & b == b)
        outs = [x for x in mins if x & B != B]
        print("WIN B-mask, generators, size, outsider minima:", B, chosen, P+net, outs)
        print("outsider witness triangle:",
              [[witness(x, y) for y in outs[:i+1]] for i, x in enumerate(outs)])
        print("principal minima with witnesses against outsiders (principal pairs use 0):",
              [(x, [witness(x, y) for y in outs]) for x in mins if x & B == B],
              flush=True)

codes = [0]
for i in range(8):
    codes = [s | b for s in codes for b in (0, 1 << i, 1 << (15-i))]
assert len(set(codes)) == 3**8

for r, u, v in [(28,7,2), (27,7,2), (1,6,2), (24,7,1), (28,8,2)]:
    shifts = [[(r+j*u+b*v) % N for b in range(2)] for j in range(4)]
    assert len(set(sum(shifts, []))) == 8
    U = [union(copies(B0)[shifts[j][(a >> j) & 1]] for j in range(4))
         for a in range(16)]
    assert all(any(x & U[a] & U[b] == x for x in copies(B0))
               for a in range(16) for b in range(a+1) if a ^ b != 15)
    exact(B0, U, codes, ("four-pair", r, u, v), detail=(r,u,v)==(28,7,2))

B8 = B0 | copies(B0)[7]
for B in (B0, B8):
    for pairs in [((28,6),(1,2),(7,14)), ((2,3),(8,9),(15,16))]:
        parts = [copies(B)[i] | copies(B)[j] for i, j in pairs]
        U = [parts[i] | parts[j] for i, j in combinations(range(3), 2)]
        exact(B, U, range(8), ("three-generator", B.bit_count(), pairs))

# Global rejection test: for k selected generators, g <= sum(g_i)
# and ell >= max(ell_i). Thus ell_i >= k*g_i for every possible
# generator rules out a strict win without assuming disjoint losses.
pairs = [(i, (i+h) % N) for i in range(N) for h in (1, 7)]
paired_quads = sorted({tuple(sorted(p+q)) for p, q in combinations(pairs, 2)
                       if len(set(p+q)) == 4})
for B, quads, k, label in [
    (B0, combinations(range(N), 4), 8, "all four distinct shifts"),
    (B0, paired_quads, 3, "two disjoint gap-1/7 pairs"),
    (B8, paired_quads, 3, "two disjoint gap-1/7 pairs"),
]:
    total = inert = below = equal = 0
    worst = None
    for q in quads:
        total += 1
        u = union(copies(B)[i] for i in q)
        g, ell = singleton(B, u)
        if not g:
            inert += 1
            continue
        below += ell < k*g
        equal += ell == k*g
        if worst is None or ell*worst[1] < worst[0]*g:
            worst = (ell, g, q, u)
    ell, g, q, u = worst
    print("GLOBAL", B.bit_count(), label, "threshold", k,
          "shift-quartets/inert/below/equal", (total, inert, below, equal),
          "min loss/gain", str(Fraction(ell, g)),
          "attained at (shifts,U-mask,g,loss)", (q, u, g, ell), flush=True)
```
