```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
from fractions import Fraction

edges = list(combinations(range(5), 2))
p, q = (0, 1), (2, 3)
edges = [e for e in edges if e not in (p, q)] + [p, q]
cols = [31 ^ (1 << u) ^ (1 << v) for u, v in edges]

def rank(m):
    pivots = {}
    for j, v in enumerate(cols):
        if (m >> j) & 1:
            while v and v.bit_length() in pivots:
                v ^= pivots[v.bit_length()]
            if v:
                pivots[v.bit_length()] = v
    return len(pivots)

rk = [rank(m) for m in range(1024)]
census = Counter()
for m in range(1, 1024):
    if m.bit_count() == rk[m]+1 and all(rk[m^(1<<k)] == rk[m] for k in range(10) if m>>k&1):
        census[m.bit_count(), (m>>8)&1, (m>>9)&1] += 1
print("R10 circuits by size and presence of 12,34:", sorted(census.items()))

expected = {
    1: [237, 267002, 13157751, 101835830, 143859338, 19104635],
    2: [322, 355526, 17132741, 130444353, 181973307, 23921953],
    3: [373, 409976, 19477100, 146878019, 203505211, 26615675],
    4: [390, 428430, 20253065, 152253046, 210486663, 27481417],
}

def direct(a, b):
    n = 8+a+b
    end = (1<<n)-1
    pm = ((1<<a)-1)<<8
    qm = ((1<<b)-1)<<(8+a)
    ranks = bytearray(rk[(m&255) | ((m&pm != 0)<<8) | ((m&qm != 0)<<9)] for m in range(end+1))
    core = [0]*(end+1)
    covers = {}
    hyper = Counter()
    for m in range(1,end+1):
        keep = m
        bits = m
        while bits:
            e = bits & -bits
            bits ^= e
            if ranks[m^e] != ranks[m]:
                keep ^= e
        core[m] = keep
        if keep != m:
            continue
        if m.bit_count()-ranks[m] == 1:
            hyper[m.bit_count()] += 1
        children = {core[m^(1<<k)] for k in range(n) if m>>k&1}
        covers[m] = [(c, ((m^c)&-(m^c)).bit_length()-1) for c in children]

    # Theorem 4.9: count labeled maximal chains by isolated ascents,
    # forbidding a final ascent. No orbit weights or Chow recurrence here.
    width = factorial(n).bit_length()+1
    radix = 1<<width
    @lru_cache(None)
    def chains(m, prev, prior_ascent):
        if m == 0:
            return 1
        ans = 0
        for c, lab in covers[m]:
            asc = prev < lab
            if asc and (prior_ascent or c == 0):
                continue
            ans += chains(c, lab, asc) << (width if asc else 0)
        return ans

    packed = chains(end, n, False)
    g = []
    while packed:
        g.append(packed & (radix-1))
        packed >>= width
    chains.cache_clear()
    assert g == expected[b], (a,b,g)
    predicted = Counter({2:comb(a,2)+comb(b,2)})
    for (size,i,j), count in census.items():
        predicted[size] += count*a**i*b**j
    assert hyper == predicted
    return len(covers)+1, sorted(hyper.items()), Fraction(hyper[6],sum(hyper.values())), g

for b in (4,1,2,3):
    a = 8-b
    print((a,b), "labeled flats, hyperplanes by complement size, Boolean fraction, flag gamma:",
          *direct(a,b), flush=True)
```
