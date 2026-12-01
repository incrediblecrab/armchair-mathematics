```python
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb
import numpy as np
import sympy as sp

edges = [(i, j) for i in range(3) for j in range(3, 6)]
def graphic_rank(mask):
    p = list(range(6))
    def root(i):
        while i != p[i]:
            i = p[i]
        return i
    for b, (i, j) in enumerate(edges):
        if mask >> b & 1:
            p[root(i)] = root(j)
    return 6 - len({root(i) for i in range(6)})

rk = [graphic_rank(i) for i in range(512)]
flats = [a for a in range(512) if all(
    rk[a | (1 << j)] > rk[a] for j in range(9) if not a >> j & 1)]
@lru_cache(None)
def seedflags(a, mask):
    if not mask:
        return 1
    bit = mask & -mask
    return sum(seedflags(b, mask ^ bit) for b in flats
               if a & b == a and rk[b] == bit.bit_length())
seed = tuple(seedflags(0, s) for s in range(16))
print("seed rank counts", sorted(Counter(rk[a] for a in flats).items()),
      "flag counts by mask", seed, flush=True)

# For each requested flag, choose its last horizontal flat, or none.
# Its projection is a flag after coalescing a possible equal pair and
# dropping the old endpoints. The last horizontal functional fixes all earlier ones.
@lru_cache(None)
def rows(r):
    oldmask = (1 << (r-1)) - 1
    out = []
    for s in range(1 << r):
        terms = []
        bits = s
        while bits:
            b = bits & -bits
            p = ((s & (2*b-1)) | ((s & -(2*b)) >> 1)) & oldmask
            terms.append((p, b.bit_length()))
            bits ^= b
        out.append((s >> 1, s & 1, terms))
    return out

@lru_cache(None)
def forward(word):
    if not word:
        return seed
    old = forward(word[:-1])
    q, keep = word[-1]
    r = 4 + len(word)
    powers = [q**i for i in range(r+1)]
    return tuple((old[z] if keep or not needs_apex else 0)
                 + sum(old[p]*powers[k] for p, k in terms)
                 for z, needs_apex, terms in rows(r))

# Expand the logged A^{-1} recurrence by chains. In gamma coordinates
# 1+...+x^j is u[j], where u[j]=u[j-1]-t*u[j-2].
# Pack gamma by evaluating at B: each coefficient is at most the number
# of maximal flags (Thm 4.9, descent words), <= (10*16**8)**13 < B.
SHIFT = 512
B = 1 << SHIFT
u = [1, 1]
for j in range(2, 14):
    u.append(u[-1] - B*u[-2])
def weights(r):
    result = []
    for mask in range(1 << (r-1)):
        last, w, bits = 0, (-1)**(r+1+mask.bit_count()), mask
        while bits:
            b = bits & -bits
            k = b.bit_length()
            w *= u[k-last]
            last, bits = k, bits ^ b
        result.append(w*u[r-last-1])
    return tuple(result)

def unpack(n, r):
    assert n > 0
    g = []
    for _ in range((r-1)//2+1):
        g.append(n & (B-1))
        n >>= SHIFT
    assert n == 0 and min(g) > 0
    return tuple(g)

def sign_at(g, p, q):
    v, den = g[-1], 1
    for c in reversed(g[:-1]):
        den *= q
        v = v*p + c*den
    return (v > 0) - (v < 0)

def separator(a, b):
    for k in range(56):
        q = 1 << k
        p = round((a+b)*q/2)
        if a < p/q < b:
            return (p, q)
    return ((a+b)/2).as_integer_ratio()

def certify(g):
    m = len(g)-1
    roots = np.roots([c/g[-1] for c in reversed(g)])
    if max(abs(z.imag) for z in roots) == 0:
        rr = sorted((float(z.real) for z in roots), reverse=True)
        if rr[0] < 0:
            seps = tuple(separator(rr[i+1], rr[i]) for i in range(m-1))
            if all(p < 0 and (i == 0 or p*seps[i-1][1] < seps[i-1][0]*q)
                   and sign_at(g, p, q) == (-1)**(i+1)
                   for i, (p, q) in enumerate(seps)):
                return "separated", rr, seps
    t = sp.Symbol("t")
    P = sp.Poly.from_list(list(reversed(g)), t, domain=sp.ZZ)
    counts = [(f.degree(), e, int(f.count_roots(-sp.oo, 0)))
              for f, e in P.sqf_list()[1]]
    if any(n != c for n, e, c in counts):
        return "FAIL", counts, ()
    return "Sturm", counts, ()

def sweep(r, fieldwords, label):
    n = r-5
    k = n//2
    @lru_cache(None)
    def backward(suffix):
        if not suffix:
            return weights(r)
        old = backward(suffix[1:])
        q, keep = suffix[0]
        d = r - len(suffix)
        powers = [q**i for i in range(d+1)]
        out = [0]*(1 << (d-1))
        for w, (z, needs_apex, terms) in zip(old, rows(d)):
            if keep or not needs_apex:
                out[z] += w
            for p, j in terms:
                out[p] += w*powers[j]
        return tuple(out)
    counts = Counter()
    polys, lows, highs = [], None, None
    for qs in fieldwords:
        for keep in product(range(2), repeat=n):
            word = tuple(zip(qs, keep))
            g = unpack(sum(a*b for a,b in zip(forward(word[:k]), backward(word[k:]))), r)
            how, data, sep = certify(g)
            counts[how] += 1
            if how == "FAIL":
                print("CANDIDATE", r, word, "gamma", g, "factor counts", data, flush=True)
                raise SystemExit
            if how == "separated":
                if lows is None:
                    lows, highs = data[:], data[:]
                else:
                    lows = list(map(min, lows, data))
                    highs = list(map(max, highs, data))
            polys.append(g)
            if r == 9 and qs == (2,2,4,16) and keep in ((1,0,1,1), (1,1,0,1)):
                print("jump/deletion sample", qs, keep, "gamma", g, "separators", sep)
    common = None
    if counts["separated"] == len(polys) and all(
            highs[i+1] < lows[i] for i in range(len(lows)-1)):
        pts = [separator(highs[i+1], lows[i]) for i in range(len(lows)-1)]
        if all(sign_at(g,p,q) == (-1)**(i+1)
               for g in polys for i,(p,q) in enumerate(pts)):
            common = pts
    print(label, "rank", r, dict(counts), "common separators from 0", common, flush=True)
    backward.cache_clear()

for r in range(9,14):
    for q in (2,3):
        sweep(r, [(q,)*(r-5)], "fixed "+str(q))
for r in range(9,14):
    words = [s for s in combinations_with_replacement((2,4,16), r-5) if s[-1] != 2]
    sweep(r, words, "tower excluding fixed 2")
```
