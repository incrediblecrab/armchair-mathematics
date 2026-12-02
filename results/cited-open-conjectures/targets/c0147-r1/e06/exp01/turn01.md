```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, factorial, prod
import numpy as np

def partitions(n, cap):
    if not n:
        yield ()
    for i in range(min(n, cap), 0, -1):
        for tail in partitions(n-i, i):
            yield (i,) + tail

@cache
def character(beads, rho):
    if not rho:
        return int(beads == (2, 1, 0))
    u, rest = rho[0], rho[1:]
    ans = 0
    for i, b in enumerate(beads):
        c = b-u
        if c < 0 or c in beads:
            continue
        crossings = sum(c < x < b for x in beads)
        new = beads[:i] + (c,) + beads[i+1:]
        ans += (-1)**crossings * character(tuple(sorted(new, reverse=True)), rest)
    return ans

def gram(X, class_sizes, nf, weights, deg, bits):
    # Evaluate each norm polynomial at 2**bits. Recover coefficients of
    # n! times the Gram matrix first, then divide each coefficient exactly.
    w = np.array([a*b for a, b in zip(class_sizes, weights)], dtype=object)
    packed = (X*w) @ X.T
    m = len(X)
    G = np.empty((deg+1, m, m), dtype=object)
    half = 1 << (bits-1)
    mask = 2*half-1
    for i in range(m):
        for j in range(i+1):
            v = packed[i, j]
            for a in range(deg+1):
                digit = ((v+half) & mask)-half
                entry, rem = divmod(digit, nf)
                assert rem == 0
                G[a, i, j] = G[a, j, i] = entry
                v = (v-digit) >> bits
            assert v == 0
    return G

def solve(G, Q):
    T, width, m, _ = G.shape
    assert np.array_equal(G[0, 0], np.eye(m, dtype=int))
    v = np.zeros((T, Q, m), dtype=object)
    v[0, 0, 0] = 1
    # v_mu = 1 and (G v)_lambda = 0 for every strictly lower lambda.
    lower = G[:, :, 1:, :]
    for b in range(T):
        for a in range(Q):
            u = v[b, a, 1:]
            for j in range(b+1):
                for i in range(int(j == 0), min(a+1, width)):
                    u -= lower[j, i] @ v[b-j, a-i]
    return v

def multiply_cells(v, mu, k=None):
    T, Q, _ = v.shape
    for i, row in enumerate(mu):
        for col in range(1, row+1):
            a = row-col
            b = 1 + sum(x >= col for x in mu[i+1:])
            if k is not None:
                a, b = a+k*b, 0
            if a < Q and b < T:
                v[b:, a:] -= v[:T-b, :Q-a].copy()
    return v

def normalize(v, n):
    for _ in range(n):
        v = v.cumsum(axis=1)
    return v

def direct(mu, k, D, X, rhos, sizes, nf):
    # Specialize the power-sum norms BEFORE constructing the Gram matrix.
    n = sum(mu)
    bits = (2*nf*(1 << n)*comb(n+D, D)).bit_length()+1
    W = []
    for rho in rhos:
        p = [1]+[0]*D
        for u in rho:
            for a in range(D, u-1, -1):
                p[a] -= p[a-u]
            for a in range(k*u, D+1):
                p[a] += p[a-k*u]
        W.append(sum(c << (bits*i) for i, c in enumerate(p)))
    G = gram(X, sizes, nf, W, D, bits)[None, ...]
    return normalize(multiply_cells(solve(G, D+1), mu, k), n)[0]

totals = Counter()
examples = {}
def record(key, score, example):
    if key not in examples or score < examples[key][0]:
        examples[key] = (score, example)

for r, s, h in product((2, 3, 4), (2, 3), (2, 3)):
    mu = (3,)*r + (2,)*s + (1,)*h
    n = sum(mu)
    top = (r+s+h, r+s, r)
    # lambda <= mu iff lambda' dominates mu'. Both have at most 3 parts
    # after conjugation. Simultaneously conjugating character rows leaves
    # their products unchanged (the two sign characters cancel).
    shapes = [top] + [(n-b-c, b, c)
                      for c in range(r+1) for b in range(c, n+1)
                      if n-b-c >= max(b, top[0]) and (n-b-c, b, c) != top]
    rhos = list(partitions(n, n))
    nf = factorial(n)
    sizes = [nf // prod(u**v*factorial(v) for u, v in Counter(p).items())
             for p in rhos]
    X = np.array([[character((a+2, b+1, c), p) for p in rhos]
                  for a, b, c in shapes], dtype=object)
    character.cache_clear()

    # Each signed numerator digit is bounded by the quantity below:
    # character orthogonality gives sum_rho |chi_i chi_j|/z_rho <= 1.
    bound = nf*(1 << n)*comb(n+2, 3)
    bits = (2*bound).bit_length()+1
    num = [prod(1-(1 << (bits*u)) for u in p) for p in rhos]
    W = [[], [], [], []]
    for p, z in zip(rhos, num):
        a, b, c = (p.count(i) for i in (1, 2, 3))
        for layer, m in enumerate((1, a, comb(a+1, 2)+b,
                                    comb(a+2, 3)+a*b+c)):
            W[layer].append(z*m)
    G = np.stack([gram(X, sizes, nf, w, n, bits) for w in W])
    v = multiply_cells(solve(G, 48), mu)
    hook = np.zeros((4, 48), dtype=object)
    hook[0, 0], hook[1, 0], hook[3, 0] = 1, -3, 8-int(r >= 3)
    hook[3, int(s == 2)] -= 1
    hook[3, int(h == 2)] -= 1
    assert np.array_equal(v[:, :, 0], hook)
    v = normalize(v, n)

    # Check every target through degree 7 by a separately specialized solve.
    ck = direct(mu, 2, 7, X, rhos, sizes, nf)
    for d in range(8):
        assert np.array_equal(ck[d], sum(v[j, d-2*j] for j in range(d//2+1)))

    counts = Counter()
    neg = {}
    for i, (a, b, c) in enumerate(shapes):
        lam = (c, b-c, a-b)  # multiplicities of 3, 2, 1
        for k in range(2, 13):
            for d in range(3*k, 4*k):
                terms = tuple(v[j, d-j*k, i] for j in range(4))
                val, f = sum(terms), terms[3]
                counts["tested"] += 1
                counts["positive" if val > 0 else "negative" if val < 0
                       else "cancel_zero" if any(terms) else "all_zero"] += 1
                counts["F_negative" if f < 0 else "F_positive" if f > 0
                       else "F_zero"] += 1
                ex = ((r,s,h), lam, k, d, terms, val)
                if f < 0:
                    record("most_negative_F", f, ex)
                    if val > 0:
                        record("least_positive_with_negative_F", val, ex)
                    if val == 0:
                        counts["cancel_zero_negative_F"] += 1
                        record("zero_with_negative_F", k, ex)
                if any(terms) and val == 0:
                    record("cancellation_zero", -abs(f), ex)
                if sum(terms[:3]) < 0:
                    counts["negative_before_F"] += 1
                if val > 0 and min(terms) < 0:
                    record("least_positive_with_cancellation", val, ex)
                if val < 0:
                    neg.setdefault(k, []).append((i, d, ex))
    for k, cases in neg.items():
        check = direct(mu, k, max(d for _, d, _ in cases), X, rhos, sizes, nf)
        for i, d, ex in cases:
            assert check[d, i] == ex[-1]
            print("VERIFIED NEGATIVE (mu multiplicities, lambda multiplicities, k,d,terms,total):",
                  ex, flush=True)
    assert counts["tested"] == 77*len(shapes)
    totals.update(counts)
    print((r,s,h), "targets", len(shapes), dict(counts), flush=True)

print("TOTAL", dict(totals))
print("Examples: ((r,s,h), (#3,#2,#1 in lambda), k, d, (A,B,E,F contributions), total)")
for key, (_, ex) in examples.items():
    print(key, ex)
```
