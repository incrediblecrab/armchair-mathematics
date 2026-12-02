```python
from functools import cache
from collections import Counter
from math import comb, gcd
from fractions import Fraction
import numpy as np

def canon(s):
    return min(s, s[::-1])

@cache
def structures(n, cycle):
    out = []
    for mask in range(1 << n):
        if cycle and mask == (1 << n) - 1:
            continue
        def full(i):
            return ((mask >> (i % n)) & 1) if cycle or 0 <= i < n else 0
        if any(not full(i) and full(i-1) and full(i+1) for i in range(n)):
            continue
        runs = []
        for i in range(n):
            if full(i) and not full(i-1):
                j = i + 1
                while full(j):
                    j += 1
                runs.append((i, j))
        eligible = sum(1 << i for i in range(n)
                       if not (full(i-1) or full(i) or full(i+1)))
        out.append((tuple(runs), eligible))
    return out

@cache
def single_counts(a, b):
    return tuple(sum(comb(a, i)*2**i * comb(b, j-i)*3**(j-i)
                     for i in range(max(0, j-b), min(j, a)+1))
                 for j in range(a+b+1))

def flat_catalog(s, cycle):
    n = len(s)
    three = sum((c == '3') << i for i, c in enumerate(s))
    ss = s+s if cycle else s
    ans = Counter()
    for runs, eligible in structures(n, cycle):
        g = tuple(sorted(canon(ss[i:j]) for i, j in runs))
        b = (eligible & three).bit_count()
        counts = single_counts(eligible.bit_count()-b, b)
        for j, v in enumerate(counts):
            if cycle and not runs and j == n:
                continue
            ans[g, j] += v
    return ans

@cache
def forest_catalog(g):
    if not g:
        return {((), 0): 1}
    if len(g) == 1:
        return flat_catalog(g[0], False)
    out = Counter()
    for (a, i), u in forest_catalog(g[:1]).items():
        for (b, j), v in forest_catalog(g[1:]).items():
            out[tuple(sorted(a+b)), i+j] += u*v
    return out

@cache
def grank(g):
    return sum(len(s)+1 for s in g)

def solve(R, catalog, coloops, augmented):
    # F = D^{-1}. H = F U. Eliminate the top F term in H.
    rows = [[0]*(j+1) for j in range(R)]
    for (g, c), v in catalog.items():
        for h in range(coloops+1):
            j = grank(g)+c+h
            if j == R:
                continue
            w = v*comb(coloops, h)
            for i, f in enumerate(F(g, c+h)):
                rows[j][i] += w*f
    out = [0]*(R+int(augmented))
    for j, row in enumerate(rows):
        d = R-j
        for i, f in enumerate(row):
            a = f if d % 2 else -f
            for b in range(d+int(augmented)):
                out[i+b] += a
    assert out == out[::-1]
    return tuple(out)

@cache
def F(g, c):
    if not g and not c:
        return (1,)
    return solve(grank(g)+c, forest_catalog(g), c, True)

def gamma(f):
    a = list(f)
    n = len(f)-1
    out = []
    for i in range(n//2+1):
        v = a[i]
        out.append(v)
        for j in range(n-2*i+1):
            a[i+j] -= v*comb(n-2*i, j)
    assert not any(a)
    return tuple(out)

def delta(r):
    # Replacement coatom has lower interval U_{r-1,r}; deleted ones are Boolean.
    cat = {((), j): comb(r, j) for j in range(r-1)}
    new = solve(r-1, cat, 0, True)
    old = F((), r-1)
    return gamma(tuple(u-r*v for u, v in zip(new, old)))

def add(a, b, m=1):
    return tuple(u+m*v for u, v in zip(a, b))

def orbit(s):
    return min(x[i:]+x[:i] for x in (s, s[::-1]) for i in range(len(s)))

def primitive(a):
    g = gcd(*a)
    return tuple(v//g for v in a) if g else a

@cache
def approx(a):
    z = np.roots(tuple(reversed(a)))
    if any(abs(v.imag) > 1e-8*(1+abs(v.real)) for v in z):
        return ()
    return tuple(sorted(float(v.real) for v in z))

def ev(a, z):
    p, q = z.numerator, z.denominator
    return sum(v*p**j*q**(len(a)-1-j) for j, v in enumerate(a))

def separators(polys):
    A = {primitive(a) for a in polys if any(a)}
    if not A or any(a[0] <= 0 or a[-1] <= 0 for a in A):
        return None
    d = len(next(iter(A)))-1
    roots = [approx(a) for a in A]
    if any(len(z) != d for z in roots):
        return None
    pts = []
    for i in range(d-1):
        l, h = max(z[i] for z in roots), min(z[i+1] for z in roots)
        if not l < h < 0:
            return None
        mid = Fraction((l+h)/2)
        for bound in (4, 16, 64, 256, 4096, 10**8):
            t = mid.limit_denominator(bound)
            if t < 0 and l < t < h and all(
                    (-1)**(d-i-1)*ev(a, t) > 0 for a in A):
                pts.append(t)
                break
        else:
            return None
    if pts != sorted(set(pts)):
        return None
    return tuple(map(str, pts))

for r in range(7, 13):
    N = 1 << r
    lookup = {}
    representatives = {}
    values = []
    for mask in range(N):
        s = ''.join('3' if mask & (1 << i) else '2' for i in range(r))
        key = orbit(s)
        if key not in lookup:
            lookup[key] = gamma(solve(r, flat_catalog(key, True), 0, False))
            representatives[key] = mask
        values.append(lookup[key])
    D = delta(r)
    C = values[:]
    for i in range(r):
        for m in range(N):
            if m & (1 << i):
                C[m] = add(C[m], C[m ^ (1 << i)], -1)
    assert not any(C[-1])
    zero = (0,)*len(D)

    # Every chain sees at most one chosen copy in a given bundle, even if
    # several flats in the chain use that copy. Thus 2/3 interpolation
    # recovers the full multiaffine H_0 in the variables p_i-2.
    # First try even the enlarged bound k <= product_{i != 0} p_i.
    independent = []
    for m, a in enumerate(C):
        b = 0 if m & 1 else 2**(r-1-m.bit_count())
        independent.extend((a, add(a, D, b)))
    universal = separators(independent)

    # Substitute a common q in each marked bundle, keeping all powers
    # of q-2. At the second endpoint K=2^{r-m}q^{m-1} for m>0.
    families = []
    for key, mask in representatives.items():
        m = mask.bit_count()
        A = [zero for _ in range(m+1)]
        sub = mask
        while True:
            j = sub.bit_count()
            A[j] = add(A[j], C[sub])
            if not sub:
                break
            sub = (sub-1) & mask
        B = []
        for j, a in enumerate(A):
            kcoef = (2**(r-m)*comb(m-1, j)*2**(m-1-j)
                     if m and j < m else (2**(r-1) if not m else 0))
            B.append(add(a, D, kcoef))
        families.append((key, A, B))
    global_sep = separators([p for _, A, B in families for p in A+B])
    print("rank", r, "bracelets", len(families), "delta_gamma", D,
          "all-independent-p separators", universal,
          "all-two-valued separators", global_sep, flush=True)
    if not global_sep:
        misses = []
        for key, A, B in families:
            if separators(A+B) is None:
                misses.append(key)
        print("individual symbolic misses", len(misses), misses[:24], flush=True)
        for key, A, B in families:
            if key not in misses:
                continue
            for q in (2, 3, 5, 10, 100, 10000):
                def spec(L):
                    return tuple(sum(a[i]*(q-2)**j for j, a in enumerate(L))
                                 for i in range(len(D)))
                a, b = spec(A), spec(B)
                if separators([a, b]) is None:
                    print("numeric proposal for exact follow-up", key, q, a, b,
                          flush=True)
                    break
    if r in (7, 12):
        print("all doubles: G_0", values[0],
              "G_K", add(values[0], D, 2**(r-1)), flush=True)
```
