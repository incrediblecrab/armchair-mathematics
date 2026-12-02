```python
from collections import Counter
from itertools import combinations

# Keep the same E6 tops and maximal J. Separate the requested box from
# the longer bases to test whether the length-10 cutoff hid all witnesses.
adj = ((1,), (0, 2), (1, 3, 5), (2, 4), (3,), (2,))
def step(h, i):
    z = list(h)
    z[i] = -h[i]
    for j in adj[i]:
        z[j] += h[i]
    return tuple(z)

H = [(1,) * 6]
idx = {H[0]: 0}
L, parent, last, supp = [0], [-1], [-1], [0]
for p, h in enumerate(H):
    for i, t in enumerate(h):
        if t > 0:
            z = step(h, i)
            if z not in idx:
                idx[z] = len(H)
                H.append(z)
                L.append(L[p] + 1)
                parent.append(p)
                last.append(i)
                supp.append(supp[p] | (1 << i))
N = len(H)
poly = [1]
for e in (1, 4, 5, 7, 8, 11):
    poly = [sum(poly[max(0, k-e):k+1]) for k in range(len(poly)+e)]
assert N == 51840 and poly == [L.count(k) for k in range(37)]
mul = [tuple(idx[step(h,i)] for i in range(6)) for h in H]
dr = [sum(1 << i for i,t in enumerate(h) if t < 0) for h in H]
del H, idx

# A bit denotes a single v. le[u], pos[u], within[u] encode respectively
# v <= u, Q_v(u) > 0, and existence of a <= u with Q_v(a) > 0.
masks = {k: sum(1 << v for v,t in enumerate(L) if t == k) for k in (2,3,4)}
m2, m3, m4 = (masks[k] for k in (2,3,4))
U = m2 | m3 | m4
down, le, pos, within = [], [], [], []
for u in range(N):
    p, i = parent[u], last[u]
    ds = tuple(mul[c][i] for c in down[p]) + (p,) if u else ()
    assert len(set(ds)) == L[u] and all(L[c] < L[u] for c in ds)
    down.append(ds)
    lo = (1 << u) if 2 <= L[u] <= 4 else 0
    inside = g1 = g2 = g3 = g4 = g5 = 0
    for c in ds:
        lo |= le[c]
        inside |= within[c]
        miss = U ^ le[c]
        # g_k: at least k distinct deletion products miss this v.
        g5 |= g4 & miss
        g4 |= g3 & miss
        g3 |= g2 & miss
        g2 |= g1 & miss
        g1 |= miss
    assert not lo & ((m2 & g3) | (m3 & g4) | (m4 & g5))
    positive = lo & ((m2 & ~g2) | (m3 & ~g3) | (m4 & ~g4))
    le.append(lo)
    pos.append(positive)
    within.append(inside | positive)

def indices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit

stats = {(box,k): [0]*6 for box in ('<=10','>10') for k in masks}
hist = Counter()
by_length = Counter()
best = None
best_key = None
for b in range(N):
    if supp[b] != 63:
        continue
    box = '<=10' if L[b] <= 10 else '>10'
    zero = le[b] & ~pos[b]
    signal = zero & within[b]
    for k,m in masks.items():
        row = stats[box,k]
        for j,bits in enumerate((le[b], zero, signal)):
            row[j] += (m & bits).bit_count()
    for v in indices(signal):
        bit = 1 << v
        J = 63 & ~(dr[b] | dr[v])
        ordinary = [c for c in down[b] if pos[c] & bit]
        survivors = sum(not (dr[c] & J) for c in ordinary)
        removed = len(ordinary) - survivors
        row = stats[box,L[v]]
        row[3] += bool(removed)
        row[4] += survivors == 1
        row[5] += survivors == 0
        hist[survivors] += 1
        by_length[L[b]] += 1
        key = (survivors, not bool(removed), L[b], L[v], -removed, b, v)
        if best_key is None or key < best_key:
            best_key, best = key, (v,b,J)

print("box, length(v): comparable | zero base | zero base + positive interval |",
      "some positive neighbor removed | exactly one survives | none survives")
for k,row in stats.items():
    print(k, *row)
print("Signal pairs by length(b):", sorted(by_length.items()))
print("Surviving positive neighbors per signal pair:", sorted(hist.items()))
assert [stats['<=10',k][:3] for k in masks] == [
    [34728,23657,0], [70998,50812,0], [106392,83532,0]]

def word(u):
    out = []
    while u:
        out.append(last[u])
        u = parent[u]
    return out[::-1]

def show(u):
    return ''.join(str(i+1) for i in word(u)) or 'e'

def nodes(mask):
    return tuple(i+1 for i in indices(mask))

def embed(u,z):
    # Right-to-left greedy reduced-subword test, independent of le/within.
    out = []
    p = word(z)
    for j in range(len(p)-1,-1,-1):
        t = mul[u][p[j]]
        if L[t] < L[u]:
            out.append(j+1)
            u = t
    return None if u else tuple(reversed(out))

if best:
    v,b,J = best
    bit = 1 << v
    a = next(a for a in range(N) if pos[a] & bit and embed(a,b) is not None)
    print("COUNTEREXAMPLE" if not best_key[0] else "NEAR MISS ONLY")
    print("v, b, a, J:", show(v), show(b), show(a), nodes(J))
    print("D_R(v), D_R(b):", nodes(dr[v]), nodes(dr[b]))
    print("Subword positions v in a; a in b:", embed(v,a), embed(a,b))
    def missed(u):
        return tuple(j for j,c in enumerate(down[u],1) if embed(v,c) is None)
    for u in (b,a):
        m = missed(u)
        print(show(u), "Q =", L[v]-len(m), "missed positions =", m)
    print("Each deletion of b: position, reduced c, D_R(c), eligibility, Q(c), missed positions in c")
    for j,c in enumerate(down[b],1):
        if embed(v,c) is None:
            print(j, show(c), nodes(dr[c]), "outside")
        else:
            m = missed(c)
            print(j, show(c), nodes(dr[c]), "excluded" if dr[c]&J else "eligible",
                  L[v]-len(m), m)
```
