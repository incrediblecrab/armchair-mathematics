```python
from itertools import permutations, product
from collections import Counter
import numpy as np

def span(rows):
    s = [0]
    for r in rows:
        s += [x ^ r for x in s]
    return s

# A seed generator has expanded columns (1,x), x in F_2^3.
# Enumerate its multiplicities by exact inverse Walsh transform.
aff = []
for a, b, c in permutations(range(1, 8), 3):
    if c == a ^ b:
        continue
    cols = span([a, b, c])
    aff.extend(tuple(x ^ t for x in cols) for t in range(8))
assert len(set(aff)) == 1344

def perm(v, p):
    return tuple(v[i] for i in p)

signed = Counter()
for signs in product((-1, 1), repeat=7):
    m = tuple(3 + sum(s * (-1)**((u & x).bit_count() % 2)
                      for u, s in enumerate(signs, 1)) for x in range(8))
    if min(m) >= 0:
        assert sum(m) == 24
        signed[min(perm(m, p) for p in aff)] += 1
print("Walsh seed orbits (multiplicities, number of sign patterns):",
      sorted(signed.items()), flush=True)

def pair_counts(cap, need, i=0):
    if i == 8:
        if need == 0:
            yield ()
        return
    lo = max(0, need - sum(cap[i+1:]))
    for n in range(lo, min(cap[i], need) + 1):
        for rest in pair_counts(cap, need-n, i+1):
            yield (n,) + rest

def placements(m, odd):
    stab = [p for p in aff if perm(m, p) == m]
    for t in (range(8) if odd else (-1,)):
        if t >= 0 and (m[t] < 3 or min(p[t] for p in stab) != t):
            continue
        st = [p for p in stab if t < 0 or p[t] == t]
        left = tuple(v - 3*(i == t) for i, v in enumerate(m))
        for pairs in pair_counts(tuple(v//2 for v in left), 7 if odd else 9):
            if any(perm(pairs, p) < pairs for p in st):
                continue
            singles = tuple(v-2*n for v,n in zip(left,pairs))
            cols = ([i for i,n in enumerate(singles) for _ in range(n)]
                    + [i for i,n in enumerate(pairs) for _ in range(n)]
                    + ([t] if odd else []))
            assert len(cols) == 15
            yield cols

def quotient_data(cols):
    rows = [32767] + [sum(((x >> i) & 1) << j for j,x in enumerate(cols))
                      for i in range(3)]
    piv = {}
    for r in rows:
        while r and r.bit_length()-1 in piv:
            r ^= piv[r.bit_length()-1]
        assert r
        piv[r.bit_length()-1] = r
    reps = span([1 << i for i in range(15) if i not in piv])
    return rows, np.array(span(rows), dtype=np.uint16), np.array(reps, dtype=np.uint16)

for odd in (False, True):
    weights = [1]*7 + [2]*7 + [3] if odd else [1]*6 + [2]*9
    expanded = np.array([0], dtype=np.uint8)
    for w in weights:
        expanded = np.concatenate((expanded, expanded+w))
    allowed = (expanded % 2 == 0) & (expanded % 8 != 4)
    ext = Counter()
    histogram = Counter()
    first = None
    for m in sorted(signed):
        for cols in placements(m, odd):
            rows, seed, reps = quotient_data(cols)
            ok = np.all(allowed[reps[:,None] ^ seed], axis=1)
            assert ok[0] and len(reps) == 2048
            good = set(map(int, np.flatnonzero(ok))) - {0}
            total = [1, len(good), 0, 0]
            # Unique echelon basis in the quotient, in increasing pivot order.
            for a in good:
                pa = 1 << (a.bit_length()-1)
                bs = {b for b in good if b > a and not b & pa and b ^ a in good}
                total[2] += len(bs)
                for b in bs:
                    pb = 1 << (b.bit_length()-1)
                    for c in bs:
                        if c > b and not c & pb and c ^ b in bs:
                            total[3] += 1
                            if first is None:
                                basis = rows + [int(reps[i]) for i in (a,b,c)]
                                words = span(basis)
                                assert len(set(words)) == 128 and all(allowed[words])
                                first = (basis, sorted(Counter(map(int,expanded[words])).items()))
            histogram[total[3]] += 1
            ext.update(dict(enumerate(total)))
    print("triple/pairs/singles:", (1,7,7) if odd else (0,9,6),
          "seed placements and echelon extensions by quotient dimension:", sorted(ext.items()),
          "histogram {number of 3-extensions: placements}:", sorted(histogram.items()),
          "first folded 7-space (basis masks, expanded weight census):", first, flush=True)
```
