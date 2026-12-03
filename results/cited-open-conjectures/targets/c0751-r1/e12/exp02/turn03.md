```python
from collections import Counter
from itertools import combinations
import sympy as sp

# Audit every mode pair, not just exceptional pairs. Reduction at a split
# prime can introduce parallel rows but cannot destroy a real parallelism.
for p in (31, 47, 79, 127, 191, 239):
    I = {i*i % p for i in range(p)}
    modes = list(range(2, (p+1)//2))
    q = 1 + ((2**55)//p)*p
    while not sp.isprime(q):
        q += p
    a = 2
    while (z := pow(a, (q-1)//p, q)) == 1:
        a += 1
    zp = [pow(z, i, q) for i in range(p)]
    sq2 = int(sp.sqrt_mod(2, p))
    def rep(i):
        return min(i % p, -i % p)
    exceptional = tuple(sorted((rep(sq2-1), rep(sq2+1))))
    outputs = []
    for c in (1, -1):
        R = [r for r in range(1, (p+1)//2)
             if (c+r) % p in I and (c-r) % p in I]
        pairs = list(combinations(R, 2))
        L = {}
        inv = {}
        for m in modes:
            vals = {r: (zp[m*r % p]-zp[-m*r % p])
                       * pow((zp[r]-zp[-r]) % q, -1, q) % q for r in R}
            L[m] = [(vals[r]-vals[t]) % q for r, t in pairs]
            inv[m] = [pow(d, -1, q) for d in L[m]]
        hist = Counter()
        for h, k in combinations(modes, 2):
            ratios = [x*y % q for x, y in zip(inv[h], L[k])]
            counts = Counter(ratios)
            mx = max(counts.values())
            hist[mx] += 1
            if mx > 1:
                assert (h, k) == exceptional and mx == 2
                for rt, ratio in zip(pairs, ratios):
                    if counts[ratio] == 2:
                        r, t = rt
                        mate = tuple(sorted(rep(v*pow(sq2, -1, p))
                                            for v in (r+t, r-t)))
                        assert mate != rt and mate in pairs
                        assert ratios[pairs.index(mate)] == ratio
        outputs.append(dict(sorted(hist.items())))
    print("p, exceptional pair, histograms of max ties at c=1,-1:",
          p, exceptional, outputs)

# Full real secant census, independently of any split prime, for the tuned
# 79-gon lift. Work with integer coefficient arrays modulo Phi_79.
p, c0, h, k = 79, 1, 8, 10
I = {i*i % p for i in range(p)}
def L(m, r):
    a = [0]*p
    for j in range(1-m, m, 2):
        a[j*r % p] += 1
    return a
def diff(a, b):
    return [x-y for x, y in zip(a, b)]
A = diff(L(k, 4), L(k, 8))
B = diff(L(h, 8), L(h, 4))
def shifted_product(a, m, r, offset, out):
    # a * L_m(r) * 2cos(2pi*m*offset/p)
    for i, v in enumerate(a):
        if v:
            for j in range(1-m, m, 2):
                out[(i+j*r+m*offset) % p] += v
                out[(i+j*r-m*offset) % p] += v
D = 0
sizes = Counter()
loc = []
for c in range(p):
    groups = Counter()
    for r in range(1, (p+1)//2):
        if (c-r) % p not in I or (c+r) % p not in I:
            continue
        a = [0]*p
        shifted_product(A, h, r, c-c0, a)
        shifted_product(B, k, r, c-c0, a)
        groups[tuple(v-a[-1] for v in a[:-1])] += 1
    sizes.update(groups.values())
    D += sum(j % 2 for j in groups.values())
    if any(j > 1 for j in groups.values()):
        loc.append((c, dict(sorted(Counter(groups.values()).items()))))
print("p=79 exact global multiplicity histogram, D, centers with ties:",
      dict(sorted(sizes.items())), D, loc)
```
