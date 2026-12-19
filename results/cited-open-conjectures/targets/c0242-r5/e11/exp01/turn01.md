```python
from collections import defaultdict
from itertools import product
from math import comb

n = 8215
m = n // 2
trits = (-1, 0, 1)

def signed_row(N, last):
    v = 1
    row = []
    for k in range(last + 1):
        row.append(v)
        v = -v * (N - k) // (k + 1)
    return row

B = signed_row(n, m)
H = [0] + [-v for v in signed_row(n - 2, m - 1)]
assert B[1] == -8215 and H[1] == -1

def sparse(p):
    return {i: (u % p, v % p) for i, (u, v) in enumerate(zip(B, H))
            if u % p or v % p}

def extend(seeds, p):
    row = sparse(p)
    known = set(seeds[0])
    assert all(set(s) == known for s in seeds)
    fresh = sorted(row.keys() - known)
    left = fresh[:len(fresh)//2]
    right = fresh[len(left):]

    def entries(indices):
        states = [(0, 0, ())]
        for i in indices:
            u, v = row[i]
            states = [((a + x*u) % p, (b + x*v) % p, word + (x,))
                      for a, b, word in states for x in trits]
        return states

    table = defaultdict(list)
    for u, v, word in entries(left):
        table[u, v].append(word)
    rhs = entries(right)
    out = []
    for seed in seeds:
        u0 = sum(seed[i]*row[i][0] for i in row.keys() & known)
        v0 = sum(seed[i]*row[i][1] for i in row.keys() & known)
        for u, v, wr in rhs:
            for wl in table.get(((-u0-u) % p, (-v0-v) % p), ()):
                out.append(seed | dict(zip(fresh, wl + wr)))
    return out

prefix = extend([{}], 8209)
assert all(set(s) == set(range(7)) for s in prefix)
mid = extend(prefix, 2053)
prefixes = {tuple(s[i] for i in range(7)) for s in mid}
print("prefix counts: 8209, then 2053:", len(prefix), len(prefixes))
print("2053-compatible prefixes:", sorted(prefixes))

h = 37**2
diff = signed_row(n-1, n-1)
strip = {i: x % 37 for i, x in enumerate(diff) if x % 37}
assert strip == {j*h: (-1)**j * comb(6,j) % 37 for j in range(7)}
words = [w for w in product((0, 1), repeat=7)
         if sum(strip[j*h]*w[j] for j in range(7)) % 37 == 0]
print("37-strip words:", words)
assert words == [(0,)*7, (1,)*7]
compatible = {w for w in prefixes if w[1] == -w[0]}
assert compatible == {(0,)*7}
progressions = {t+j*h for t in (0, 1) for j in range(7)}
assert {n-i for i in progressions} == progressions
forced = set(range(7)) | {min(i, n-i) for i in progressions}
mid = [s for s in mid if not any(s[i] for i in range(7))]
assert all(s[4106] == s[4107] == 0 and
           s[2053] == s[2056] and s[2054] == s[2055] for s in mid)
assert {(s[2053], s[2054]) for s in mid} == set(product(trits, repeat=2))
forced.add(4106)
print("forced zero indices:", sorted(forced))

# Leave the two remote equalities unassigned until the search reaches them.
seeds = [{i: 0 for i in forced}]
for p in (4099, 8191, 2, 4093, 8179):
    seeds = extend(seeds, p)
    print("prime, number of partial assignments:", p, len(seeds), flush=True)
    assert seeds
keys = sorted(seeds[0])
print("assigned indices:", keys)
print("nonzero entries of final seeds:", [
    [(i, s[i]) for i in keys if s[i]] for s in seeds[:50]])
```
