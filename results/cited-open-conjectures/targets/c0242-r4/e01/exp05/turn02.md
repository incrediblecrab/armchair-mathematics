```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, prod
from fractions import Fraction
import numpy as np
import sympy as sp

C = 63
X = sp.Symbol("X")
primes = (131, 137, 139, 149)

def width_mask(w, r):
    return sum(1 << s for s in range(w + 1)
               if ((r-w) & ((w+s) | (w-s))) == 0)

all_masks = set()
total = empty = 0
for c in range(4, C+1):
    period = 1 << (2*c).bit_length()
    for r in range(period):
        ws = [width_mask(w, r) for w in range(2, c+1)]
        total += comb(c-2, 2)
        for a, b in combinations(ws[:-1], 2):
            u = a ^ b ^ ws[-1]
            if u:
                all_masks.add(u)
            else:
                empty += 1
print("C, triples, cases, empty, distinct:", C, comb(C-1, 3), total,
      empty, len(all_masks), flush=True)

# The alternating binomial sum through radius s, divided by the central
# binomial coefficient, is (-1)^s prod_{i=1}^s (M-i)/(M+i).
# Sum by parts at mask transitions. Remove the common initial factors
# through the first transition h and clear the denominator through d.
# This gives H. Since A2(M)=M^2(A0(M)-A0(M-1)), the required integer
# roots are exactly those of gcd(H(X), H(X-1)) in the target range.
groups = defaultdict(list)
for u in all_masks:
    transitions = u ^ (u >> 1)
    h = (transitions & -transitions).bit_length()-1
    groups[h, u.bit_length()-1].append(u)
del all_masks

def table(h, d, p):
    x = np.arange(p, dtype=np.int32)
    rows = np.empty((d-h+1, p), dtype=np.int32)
    suffix = np.ones(p, dtype=np.int32)
    for s in range(d, h-1, -1):
        rows[s-h] = suffix
        suffix = suffix*(x+s) % p
    prefix = np.ones(p, dtype=np.int32)
    for s in range(h, d+1):
        rows[s-h] = rows[s-h]*prefix*((-1)**s) % p
        prefix = prefix*(x-s-1) % p
    return rows

after = Counter()
survivors = []
for (h, d), masks in groups.items():
    u = np.asarray(masks, dtype=np.uint64)
    shifts = np.arange(h, d+1, dtype=np.uint64)
    for p in primes:
        if not len(u):
            break
        T = table(h, d, p)
        kept = []
        for i in range(0, len(u), 1024):
            chunk = u[i:i+1024]
            bits = ((chunk[:, None] >> shifts) & 1).astype(np.int32)
            diff = bits.copy()
            diff[:, :-1] -= bits[:, 1:]
            zero = (diff @ T) % p == 0
            keep = np.any(zero & np.roll(zero, 1, axis=1), axis=1)
            kept.append(chunk[keep])
        u = np.concatenate(kept)
        after[p] += len(u)
    survivors.extend((h, d, int(v)) for v in u)
print("Masks surviving successive necessary modular gcd-root tests:",
      [(p, after[p]) for p in primes], flush=True)

@lru_cache(maxsize=256)
def exact_basis(h, d):
    one = sp.Poly(1, X, domain=sp.ZZ)
    suffix = [one]*(d-h+1)
    for s in range(d-1, h-1, -1):
        suffix[s-h] = suffix[s+1-h]*sp.Poly(X+s+1, X, domain=sp.ZZ)
    prefix = one
    result = []
    for s in range(h, d+1):
        result.append(((-1)**s)*prefix*suffix[s-h])
        prefix *= sp.Poly(X-s-1, X, domain=sp.ZZ)
    return result

def Hpoly(h, d, u):
    return sum(((((u >> s) & 1)-((u >> (s+1)) & 1))*v
                for s, v in zip(range(h, d+1), exact_basis(h, d))),
               sp.Poly(0, X, domain=sp.ZZ))

def direct(u, m, j):
    R = Fraction(1)
    ans = 0
    for s in range(u.bit_length()):
        if (u >> s) & 1:
            ans += (1 if s == 0 else 2)*(-1)**s*s**j*R
        R *= Fraction(m-s, m+s+1)
    return ans

for h, d in sorted(groups)[::13]:
    u = groups[h, d][0]
    m = 2*d+7
    H = Hpoly(h, d, u)
    for z in (m-1, m):
        exact = Fraction(int(H.eval(z))*prod(z-i for i in range(1, h+1)),
                         prod(z+i for i in range(1, d+1)))
        assert exact == direct(u, z, 0)
    assert direct(u, m, 2) == m*m*(direct(u, m, 0)-direct(u, m-1, 0))

degrees = Counter()
root_counts = Counter()
hits = []
for idx, (h, d, u) in enumerate(survivors):
    H = Hpoly(h, d, u)
    G = H.gcd(H.shift(-1))
    degrees[int(G.degree())] += 1
    if G.degree() == 0:
        continue
    for root in G.ground_roots():
        if not root.is_Integer:
            continue
        m = int(root)
        root_counts[m] += 1
        if m <= 4096:
            continue
        assert direct(u, m, 0) == direct(u, m, 2) == 0
        ws = {w: width_mask(w, m) for w in range(2, C+1)}
        for a, b, c in combinations(ws, 3):
            if ws[a] ^ ws[b] ^ ws[c] == u:
                hits.append((a, b, c, m, [s for s in range(d+1) if u >> s & 1]))
print("Exact gcd degree counts among survivors:", sorted(degrees.items()))
print("Integer roots among survivors (before range/residue):", sorted(root_counts.items()))
print("Admissible hits:", len(hits), hits[:10])
```
