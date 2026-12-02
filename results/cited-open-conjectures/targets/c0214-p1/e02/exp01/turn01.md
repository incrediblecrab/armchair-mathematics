```python
from math import comb, lcm
from fractions import Fraction
from functools import cache
from itertools import combinations
from random import Random

# Common denominator for log(1+Delta) applied to any entry used below.
MAXW = 64
D = lcm(*range(1, 2 * MAXW + 1))

@cache
def weights(n):
    # For Delta F = g of degree < n, D*F'(r) = sum_s weights(n)[s]*g(r+s).
    return tuple((-1)**s * sum(comb(k, s) * (D // (k + 1))
                               for k in range(s, n)) for s in range(n))

@cache
def pair_deriv(W, ell, r, b, i):
    # i is one-based. Increasing source height means DECREASING z.
    # Q(N) sums f_1(z)f_i(w)-f_i(z)f_1(w) over N > z > w >= 0.
    ans = 0
    for s, weight in enumerate(weights(W + b)):
        z = r + s
        a1, ai = z + W - ell, z + b - 1 - ell + i
        ans += weight * (comb(a1, W-1) * comb(ai, b)
                         - comb(ai, b-1) * comb(a1, W))
    return ans

@cache
def single_deriv(W, ell, r):
    return sum(weight * comb(r + s + W - ell, W-1)
               for s, weight in enumerate(weights(W)))

def connected_linear(L, M):
    """D*[t]Omega; all rows nonempty and adjacent rows overlap."""
    W, ell, p = L[0], len(L), len(M)
    m = ell - p
    if not m:
        k = W - M[-1]
        den = k * comb(k-1, ell-1)
        assert D % den == 0
        return D // den

    r = m - 1
    v = [0] + [pair_deriv(W, ell, r, L[i], i+1) for i in range(1, ell)]
    total = single_deriv(W, ell, r) if m % 2 else 0

    # At t=0 there are only r=m-1 free sources. In the Pfaffian
    # derivative the differentiated pair is wedged with all choices of
    # r-1 old sources. For odd m there is also a differentiated singleton
    # wedged with all r old sources. Every constant column has first row
    # zero. On rows 2..ell, [fixed columns | old free columns] is unit
    # lower triangular, so the pair cofactors need just this one solve.
    for j, mu in enumerate(M):
        q = v[j+1]
        for i in range(j+2, ell):
            dx = L[i] - mu
            if dx >= 0:
                v[i] -= q * comb(dx + i-j-1, i-j-1)
    for a in range(r):
        pivot = p + 1 + a
        q = v[pivot]
        total += (-1)**a * q
        for i in range(pivot+1, ell):
            v[i] -= q * comb(L[i]-1 + i-pivot, i-pivot)
    return (-1)**p * total

def inside(a, b):
    return len(a) <= len(b) and all(x <= y for x, y in zip(a, b))

def classify(L, M):
    mu = M + (0,) * (len(L)-len(M))
    rows = [i for i in range(len(L)) if L[i] != mu[i]]
    if not rows:
        return "empty", 0
    lo, hi = rows[0], rows[-1]
    if len(rows) != hi-lo+1 or any(mu[i] > L[i+1] for i in range(lo, hi)):
        return "disconnected", 0
    return "connected", connected_linear(L[lo:hi+1], M[lo:hi+1])

def partitions(w):
    return [tuple(i+1 for i in range(w-1, -1, -1) if mask >> i & 1)
            for mask in range(1 << w)]

def det(A):
    A = [row[:] for row in A]
    sign = prev = 1
    for j in range(len(A)-1):
        k = next((i for i in range(j, len(A)) if A[i][j]), None)
        if k is None:
            return 0
        if k != j:
            A[j], A[k] = A[k], A[j]
            sign = -sign
        pivot = A[j][j]
        for i in range(j+1, len(A)):
            for h in range(j+1, len(A)):
                A[i][h] = (pivot*A[i][h] - A[i][j]*A[j][h]) // prev
        prev = pivot
    return sign*A[-1][-1]

def unsummed(L, M, t):
    ell, p = len(L), len(M)
    fixed = [(u-1, j) for j, u in enumerate(M, 1)]
    def paths(dx, dy):
        return comb(dx+dy, dx) if min(dx, dy) >= 0 else 0
    ans = 0
    for heights in combinations(range(p+1, t+ell), ell-p):
        src = fixed + [(0, h) for h in heights]
        ans += det([[paths(b-1-x, t+i-1-y) for x, y in src]
                    for i, b in enumerate(L, 1)])
    return ans

def strict_chains(L, M, parts):
    I = sorted((x for x in parts if inside(M, x) and inside(x, L)), key=sum)
    pred = [[j for j in range(i) if inside(I[j], x)] for i, x in enumerate(I)]
    old = [1] + [0]*(len(I)-1)
    counts = []
    for _ in range(sum(L)-sum(M)):
        old = [sum(old[j] for j in js) for js in pred]
        counts.append(old[-1])
    return counts

parts9 = partitions(9)
rng = Random(710)
examples = [(tuple(range(9, 0, -1)), ()), ((7, 5, 2, 1), (3, 1))]
while len(examples) < 32:
    L, M = rng.choice(parts9), rng.choice(parts9)
    if inside(M, L) and L != M and len(L)-len(M) >= 1:
        examples.append((L, M))
for L, M in examples:
    chains = strict_chains(L, M, parts9)
    ref = sum(Fraction((-1)**(j-1)*c, j) for j, c in enumerate(chains, 1))
    got = Fraction(classify(L, M)[1], D)
    assert got == ref, (L, M, got, ref)
    for t in (1, 2, 3):
        expect = sum(comb(t, j)*c for j, c in enumerate(chains, 1) if j <= t)
        assert unsummed(L, M, t) == expect, (L, M, t, expect)
print("32 width<=9 intervals: strict-chain derivatives and 96 unsummed counts agree.",
      flush=True)

counts = dict(empty=0, connected=0, disconnected=0)
minimum = None
for L in parts9:
    for M in parts9:
        if inside(M, L):
            kind, v = classify(L, M)
            counts[kind] += 1
            if kind == "connected":
                assert v > 0, (L, M, Fraction(v, D))
                if minimum is None or v < minimum[0]:
                    minimum = v, L, M
assert counts == dict(empty=512, connected=62230, disconnected=29636), counts
assert Fraction(minimum[0], D) == Fraction(128, 109395), minimum
print("Width<=9:", counts, "minimum", Fraction(minimum[0], D), minimum[1:], flush=True)

def inners(L, p, prefix=()):
    j = len(prefix)
    if j == p:
        yield prefix
        return
    cap = min(L[j+1], prefix[-1]-1) if j else L[1]
    for x in range(p-j, cap+1):
        yield from inners(L, p, prefix+(x,))

def jagged(a):
    return any(x-y > 1 for x, y in zip(a, a[1:]))

def exhaustive(w):
    for L in partitions(w):
        if not L or L[0] != w or not jagged(L):
            continue
        for p in range(2, len(L)-1):
            for M in inners(L, p):
                if jagged(M):
                    yield L, M

def samples(w, n):
    seen = set()
    while len(seen) < n:
        ell = rng.randint(4, min(w-1, 16))
        L = (w,) + tuple(sorted(rng.sample(range(1, w), ell-1), reverse=True))
        p = rng.randint(2, ell-2)
        xs = []
        for j in range(p):
            hi = min(L[j+1], xs[-1]-1) if xs else L[1]
            xs.append(rng.randint(p-j, hi))
        M = tuple(xs)
        if jagged(L) and jagged(M) and (L, M) not in seen:
            seen.add((L, M))
            yield L, M

def search(label, shapes):
    n = zeros = 0
    by_m = {}
    best = None
    for L, M in shapes:
        v = connected_linear(L, M)
        n += 1
        m = len(L)-len(M)
        by_m[m] = by_m.get(m, 0) + 1
        if v < 0:
            print("NEGATIVE CANDIDATE", L, M, Fraction(v, D), flush=True)
            if L[0] <= 12:
                cs = strict_chains(L, M, partitions(L[0]))
                cert = sum(Fraction((-1)**(j-1)*c, j) for j, c in enumerate(cs, 1))
                assert cert == Fraction(v, D)
                print("Independent strict-chain certificate c_1,...,c_n:", cs, flush=True)
            return False
        zeros += v == 0
        if best is None or v < best[0]:
            best = v, L, M
    print(label, "tested", n, "zero", zeros, "negative 0",
          "counts by retained diagonals", sorted(by_m.items()),
          "minimum", Fraction(best[0], D), "at", best[1:], flush=True)
    return True

for w in (10, 11, 12):
    if not search(("exhaustive jagged, no empty rows, width", w), exhaustive(w)):
        break
else:
    for w in (14, 16, 20, 24, 32, 48, 64):
        if not search(("sampled jagged, width", w), samples(w, 500)):
            break
```
