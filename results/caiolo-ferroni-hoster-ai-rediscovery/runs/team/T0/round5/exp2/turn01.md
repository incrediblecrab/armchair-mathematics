```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from math import comb
import numpy as np
import sympy as sp

x = sp.Symbol("x")
base = list(combinations((0, 1, 2, 3), 2)) + list(combinations((0, 4, 5, 6), 2))
cross = [(i, j) for i in (1, 2, 3) for j in (4, 5, 6)]
perms = list(permutations(range(3)))

def orbit(m):
    return {sum(1 << (3*a+b) for i in range(3) for j in range(3)
                if m >> (3*i+j) & 1
                for a, b in [(q[j], p[i]) if t else (p[i], q[j])])
            for p in perms for q in perms for t in (0, 1)}

def encode(*rows):
    return sum(int(c) << i for i, c in enumerate("".join(rows)))

def rows(m):
    return "/".join("".join(str((m >> (3*i+j)) & 1) for j in range(3))
                    for i in range(3))

controls = {min(orbit(encode("110","100","001"))): "P4+K2",
            min(orbit(encode("110","001","001"))): "2P3"}
orbits = {}
remaining = {m for m in range(512) if m.bit_count() in (3, 4, 5)}
while remaining:
    m = min(remaining)
    o = orbit(m)
    assert min(o) == m and o <= remaining
    orbits[m] = len(o)
    remaining -= o
print("orbits by weight:",
      [(w, sum(m.bit_count() == w for m in orbits),
        sum(n for m,n in orbits.items() if m.bit_count() == w)) for w in (3,4,5)],
      flush=True)

@lru_cache(None)
def universe(n):
    ids = np.arange(1 << n, dtype=np.int32)
    card = np.fromiter((i.bit_count() for i in range(1 << n)), np.int8)
    return ids, card

def rank_flats(edges, second_oracle):
    n = len(edges)
    ids, card = universe(n)
    indep = np.ones(len(ids), dtype=bool)
    dense = []
    for W in range(128):
        k = W.bit_count()
        if k < 2:
            continue
        mask = sum(1 << i for i,(u,v) in enumerate(edges)
                   if (W >> u) & (W >> v) & 1)
        cost = 2*k-3
        if mask.bit_count() > cost:
            indep &= card[ids & mask] <= cost
            dense.append((mask, cost))
    rank = np.where(indep, card, np.int8(0))
    for i in range(n):
        p = rank.reshape(-1, 2, 1 << i)
        np.maximum(p[:,1], p[:,0], out=p[:,1])
    if second_oracle:
        # Lovasz-Yemini: cover edges by induced vertex sets, paying 2|W|-3.
        # Uncovered edges are singleton parts. Overlaps can be assigned to
        # one covering part without increasing cost, so this is a partition minimum.
        alt = card.copy()
        for mask,cost in dense:
            alt = np.minimum(alt, alt[ids & ~mask] + cost)
        assert np.array_equal(rank, alt)
    flat = np.ones(len(ids), dtype=bool)
    for i in range(n):
        p = rank.reshape(-1, 2, 1 << i)
        flat.reshape(-1, 2, 1 << i)[:,0] &= p[:,0] < p[:,1]
    return rank, flat

# Type zero is a nonflat/unprocessed flat. All others record (rank, F*).
types = [None]
type_index = {}
def intern(j, f):
    key = (j, tuple(f))
    if key not in type_index:
        type_index[key] = len(types)
        types.append(key)
    return type_index[key]

@lru_cache(None)
def contribution(k, t):
    j, f = types[t]
    d = k-j
    assert d > 0
    return tuple((-1)**(d+1) * sum(f[max(0,a-d):min(j,a)+1]) for a in range(k+1))

@lru_cache(None)
def augmented(k, histogram):
    f = [0]*(k+1)
    for t, count in histogram:
        for i, c in enumerate(contribution(k, t)):
            f[i] += count*c
    assert f == f[::-1] and min(f) > 0
    return intern(k, f)

boolean = [intern(0, (1,))]
for k in range(1,12):
    boolean.append(augmented(k, tuple((boolean[j], comb(k,j)) for j in range(k))))

@lru_cache(None)
def small_subsets(mask):
    s = mask
    out = []
    while True:
        out.append(s)
        if not s:
            return np.array(out, dtype=np.int32)
        s = (s-1) & mask

def get_h(rank, flat):
    N = len(rank)
    n = N.bit_length()-1
    r = int(rank[-1])
    ids, card = universe(n)
    table = np.zeros(N, dtype=np.int32)
    for k in range(r+1):
        table[flat & (card == k) & (rank == k)] = boolean[k]
    for k in range(1,r+1):
        for raw in ids[flat & (rank == k) & (card > k)]:
            s = int(raw)
            sub = ((small_subsets(s >> 8)[:,None] << 8) |
                   small_subsets(s & 255)).ravel()
            counts = np.bincount(table[sub])
            hist = tuple((int(t),int(counts[t])) for t in np.flatnonzero(counts)
                         if t)
            table[s] = augmented(k, hist)
    assert np.array_equal(table != 0, flat)
    h, xh = [0]*(r+1), [0]*(r+1)
    counts = np.bincount(table)
    for t in np.flatnonzero(counts)[1:]:  # handle zero separately below if absent
        j, f = types[int(t)]
        d = r-j
        mult = int(counts[t]) * (-1)**d
        for i, a in enumerate(f):
            h[i+d] += mult*a
            xh[i] += mult*a
    assert counts[0] > 0
    assert h[-1] == 0 and xh == [0]+h[:-1]
    h.pop()
    assert h == h[::-1] and min(h) > 0
    spanning = card[rank == r]
    assert h[0] == (-1)**r * (len(spanning)-2*int(np.count_nonzero(spanning % 2)))
    return h

def certify(h):
    p = sp.Poly.from_list(h[::-1], gens=x, domain=sp.QQ)
    s = p.sqf_part()
    chain = s.sturm()
    def variations(values):
        signs = [sp.sign(v) for v in values if v != 0]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    return (s.degree(), variations(q.LC()*(-1)**q.degree() for q in chain),
            variations(q.eval(0) for q in chain))

def gamma(h):
    d = len(h)-1
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return g

results = {}
for m in sorted(orbits, key=lambda a: (a.bit_count(),a)):
    edges = base + [e for i,e in enumerate(cross) if m >> i & 1]
    rank, flat = rank_flats(edges, m in controls)
    assert rank[4095] == 10 and rank[-1] == 11
    assert all(rank[4095 | (1 << i)] == 11 for i in range(12,len(edges)))
    h = get_h(rank, flat)
    cert = certify(h)
    g = gamma(h)
    results[m] = (h,g,cert)
    print(rows(m), "orbit", orbits[m], "flats", int(flat.sum()),
          "H[0:6]", h[:6], "(sqfdeg,V-,V0)", cert, controls.get(m,""), flush=True)

print("distinct H:", len({tuple(h) for h,g,c in results.values()}))
# Look for a common exact sign certificate, independent of the Sturm chains.
for e in range(-18,6):
    a,b = (1,1 << -e) if e < 0 else (1 << e,1)
    vals = [sum(c*(-a)**i*b**(5-i) for i,c in enumerate(g))
            for h,g,cert in results.values()]
    if min(vals)>0 or max(vals)<0:
        print("gamma cut -2^", e, "sign", "+" if min(vals)>0 else "-",
              "min cleared magnitude", min(map(abs,vals)))
```
