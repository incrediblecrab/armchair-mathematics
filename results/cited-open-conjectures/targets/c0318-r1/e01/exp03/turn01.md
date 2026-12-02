```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod

G = (0, 1, 2, 4, 8, 16, 32)
pairs = list(product(G, repeat=2))
C = [comb(2*k, k) // (k+1) for k in range(70)]
D = [(i, j) for i, j in combinations(range(7), 2) if 1 < j-i < 6]
print("Chord bits in increasing bit order, using marked-vertex indices:", D)

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

regions = {}
def dissect(m, start, faces):
    assert m not in regions
    regions[m] = [(len(f)-2, int(3 in f and 4 in f), int(6 in f and 0 in f))
                  for f in faces]
    for h in range(start, len(D)):
        i, j = D[h]
        for k, f in enumerate(faces):
            if i in f and j in f:
                l, r = f.index(i), f.index(j)
                u, v = f[l:r+1], f[:l+1] + f[r:]
                assert min(len(u), len(v)) >= 3
                dissect(m | (1 << h), h+1, faces[:k] + (u, v) + faces[k+1:])
                break

dissect(0, 0, (tuple(range(7)),))
assert Counter(m.bit_count() for m in regions) == {0:1, 1:14, 2:56, 3:84, 4:42}
descending = sorted(regions, key=int.bit_count, reverse=True)
M = sorted(set(regions) - {0})
weights, groups, star = {}, defaultdict(list), {}
for a, b in pairs:
    p = a, b
    n = 7+a+b
    marks = [0, 1, 2, 3, 4+a, 5+a, 6+a]
    # The extra vertices enlarge the incident face; neither gap side is imposed.
    w = {m: prod(C[k+a*x+b*y] for k, x, y in fs) for m, fs in regions.items()}
    for h, (i, j) in enumerate(D):
        d = marks[j] - marks[i]
        assert w[1 << h] == C[d-1] * C[n-d-1]
    star[p] = C[n-3]
    assert max(w[1 << h] for h in range(14)) == star[p]
    for m in descending:
        if m:
            s = (m-1) & m
            while True:
                w[s] -= w[m]
                if not s:
                    break
                s = (s-1) & m
    assert min(w.values()) >= 0 and sum(w.values()) == C[n-2]
    if p == (0, 0):
        assert all(w[m] == int(m.bit_count() == 4) for m in w)
    weights[p] = [w[m] for m in M]
    live = sum(1 << i for i, m in enumerate(M) if w[m])
    groups[live].append(p)

adj = [sum(1 << j for j, t in enumerate(M) if i != j and s & t)
       for i, s in enumerate(M)]
cliques = []
def bron_kerbosch(r, p, x):
    if not p:
        if not x:
            cliques.append(r)
        return
    pivot = max(bits(p | x), key=lambda i: (p & adj[i]).bit_count())
    for i in bits(p & ~adj[pivot]):
        b = 1 << i
        bron_kerbosch(r | b, p & adj[i], x & adj[i])
        p ^= b
        x |= b

bron_kerbosch(0, (1 << len(M))-1, 0)
print("Maximal cliques on all 196 nonempty masks:", len(cliques), flush=True)

# Pack independent exact integer scores into fields wider than any family weight.
width = C[-1].bit_length()
field = (1 << width)-1
best = {p: (-1, 0) for p in pairs}
for live, params in groups.items():
    packed = [sum(weights[p][i] << (j*width) for j, p in enumerate(params))
              for i in range(len(M))]
    projected = {r & live for r in cliques}
    nontrivial = 0
    for q in projected:
        common, score = (1 << len(D))-1, 0
        for i in bits(q):
            common &= M[i]
            score += packed[i]
        if common:
            continue
        nontrivial += 1
        for p in params:
            v = score & field
            if v > best[p][0] or (v == best[p][0] and q < best[p][1]):
                best[p] = v, q
            score >>= width
        assert score == 0
    print("Support class:", params[0], "grid points:", len(params),
          "live nonempty masks:", live.bit_count(), "distinct nontrivial projections:", nontrivial)

def gap(p):
    return best[p][0] - star[p]

def ratio(p):
    return Fraction(best[p][0], star[p])

for a, b in pairs:
    assert best[a,b][0] == best[b,a][0] >= 0
print("Signed gap = best with no common live marked chord minus ear star; columns b =", G)
for a in G:
    print("a =", a, [gap((a,b)) for b in G])
print("Counts (strictly above, tied, strictly below):",
      [sum(gap(p) > 0 for p in pairs), sum(gap(p) == 0 for p in pairs),
       sum(gap(p) < 0 for p in pairs)])
top = max(map(ratio, pairs))
print("Highest proportion of star:", top, "at", [p for p in pairs if ratio(p) == top])

samples = {(0,0), (0,1), (1,1), (0,32), (1,32), (32,32),
           max(pairs, key=ratio), max(pairs, key=gap)}
samples.update(p for p in pairs if gap(p) > 0)
for p in sorted(samples):
    v, q = best[p]
    ids = list(bits(q))
    traces = [M[i] for i in ids]
    assert all(s & t for s, t in combinations(traces, 2))
    assert not any(all(t & (1 << h) for t in traces) for h in range(14))
    minimal = [s for s in traces if not any(t != s and t & s == t for t in traces)]
    rebuilt = [i for i, m in enumerate(M)
               if weights[p][i] and any(s & m == s for s in minimal)]
    assert rebuilt == ids and sum(weights[p][i] for i in ids) == v
    print("Witness", p, "size", v, "star", star[p], "gap", gap(p),
          "live traces", len(ids), "minimal generating masks (decimal)", minimal)
    if gap(p) > 0:
        print("Counterexample exact (trace mask, weight) list:",
              [(M[i], weights[p][i]) for i in ids])
```
