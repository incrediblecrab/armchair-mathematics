```python
from collections import Counter
from math import comb

# Bit 0 is the first of the four middle coordinates.
def pref(u, j):
    return (u & ((1 << j) - 1)).bit_count()

H = {(u, v): max(pref(u, j) + pref(v, j) - j for j in range(5))
     for u in range(16) for v in range(16)}

def passes(r, s):
    u, a, b = r
    v, c, d = s
    h = H[u, v]
    return a + c <= h and b + d <= 4 - u.bit_count() - v.bit_count() + h

all_rows = [(u, a, b) for u in range(16) for a in range(5) for b in range(5)
            if passes((u, a, b), (u, a, b))]
assert all(a + b <= 2 for u, a, b in all_rows)
heavy = [r for r in all_rows if sum(r[1:]) == 2]
for u, a, b in heavy:
    assert u == (1 << (2*a)) - 1
    for v, c, d in all_rows:
        left_holes = c + 2*a - pref(v, 2*a)
        right_ones = d + v.bit_count() - pref(v, 2*a)
        assert passes((u, a, b), (v, c, d)) == (left_holes <= a and right_ones <= b)
print("saturated rows (trace mask,A,B):", heavy)

rows = [r for r in all_rows if sum(r[1:]) < 2]
next_ok = [sum(1 << j for j, s in enumerate(rows)
               if j > i and r[0] != s[0] and passes(r, s))
           for i, r in enumerate(rows)]
counts = Counter()
witness = {}

def enumerate_tables(available, selected, c, a, b):
    # Score c + a*p + b*q, including the empty table.
    key = c, a, b
    counts[key] += 1
    witness.setdefault(key, selected)
    while available:
        bit = available & -available
        available ^= bit
        i = bit.bit_length() - 1
        _, da, db = rows[i]
        enumerate_tables(available & next_ok[i], selected | bit, c + 1, a + da, b + db)

enumerate_tables((1 << len(rows)) - 1, 0, 0, 0, 0)
print("row options by budget:", sorted(Counter(r[1:] for r in rows).items()))
print("compatible positive-row selections:", sum(k for (c,a,b), k in counts.items() if c == a+b))
print("tables incl empty, distinct affine scores:", sum(counts.values()), len(counts))

# In coordinates (p-q,q-1), a score has constant c+a+b and slopes a,a+b.
def coeff(key):
    c, a, b = key
    return c+a+b, a, a+b

vectors = {k: coeff(k) for k in counts}
front = sorted(k for k, x in vectors.items()
               if not any(k != l and all(i <= j for i, j in zip(x, y))
                          for l, y in vectors.items()))
print("undominated scores (c,a,b) for p>=q>=1:", front)

def L(d, h):
    return sum(comb(d, j) for j in range(h+1))

def K(d, t):
    free = (d-t) % 2
    return (1 << free) * L(d-free, (d-free-t)//2)

def score(k, p, q):
    c, a, b = k
    return c + a*p + b*q

records = []
for p in range(1, 24):
    for q in range(1, p+1):
        n = p+q+4
        products = [K(d, p)*K(n-d, q) for d in range(p, n-q+1)]
        M = max(products)
        assert M == max(L(p+4, 2), (p+3)*(q+3))
        key = max(counts, key=lambda k: score(k, p, q))
        S = score(key, p, q)
        assert S == max(score(k, p, q) for k in front)
        records.append((M-S, p, q, M, S, key))

print("parameter pairs:", len(records))
print("strictly below / equal / above product:",
      *(sum((gap > 0, gap == 0, gap < 0)[i] for gap, *_ in records) for i in range(3)))
print("ten smallest gaps (gap,p,q,M,S,score):", sorted(records)[:10])
print("per p, min and max gap:", [(p, min(r[0] for r in records if r[1] == p),
                                      max(r[0] for r in records if r[1] == p))
                                    for p in range(1, 24)])

gap, p, q, M, S, key = min(records)
if gap < 0:
    table = [r for i, r in enumerate(rows) if witness[key] >> i & 1]
    min_I = min(max(0, p-a-c) + (u & v).bit_count()
                for u,a,b in table for v,c,d in table)
    min_Z = min(max(0, q-b-d) + 4 - (u | v).bit_count()
                for u,a,b in table for v,c,d in table)
    assert min_I >= p and min_Z >= q
    assert S == sum(L(p,a)*L(q,b) for u,a,b in table) > M
    print("COUNTEREXAMPLE n,p,q; table; size,min_I,min_Z,M:",
          (p+q+4,p,q), table, (S,min_I,min_Z,M))
```
