```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, gcd

def cycle(a):
    r = sum(a)
    b = tuple(a[i] + a[(i+1) % 4] for i in range(4))
    cuts = [(tuple(i for i in range(4) if not (s >> i & 1)),
             sum(a[j] for j in range(4) if (s >> j | s >> ((j-1) % 4)) & 1))
            for s in range(16)]

    @cache
    def rk(c):
        return min(k + sum(c[i] for i in outside) for outside, k in cuts)

    flats = sorted(((rk(c), c) for c in product(*(range(v+1) for v in b))
                    if all(c[i] == b[i] or
                           rk(c[:i] + (c[i]+1,) + c[i+1:]) > rk(c)
                           for i in range(4))), reverse=True)
    assert flats[0] == (r, b) and flats[-1] == (0, (0,)*4)
    rows = []
    for u, (k, c) in enumerate(flats):
        row = []
        for v in range(1, u):
            l, d = flats[v]
            if all(p <= q for p, q in zip(c, d)):
                assert l > k
                row.append((v, l-k, *(p*(s+1)+q for p, q, s in zip(c, d, b))))
        rows.append(row)

    # Pack the entire polynomial into one integer. In the chain expansion
    # of C^{-1}A, at most N^r maximal chains, 2^r subchains per maximal
    # chain, and coefficient norm <= 2^r per term give a strict digit bound.
    W = r*((32*sum(b)).bit_length()+3)+2
    X = 1 << W
    rep = [(X**(q+1)-1)//(X-1) for q in range(r+1)]
    negC = [(-1)**(q+1)*rep[q] for q in range(r+1)]

    @cache
    def weights(s, n):
        return [0 if j < i else 1 if j == s else comb(n-i, j-i)
                for i in range(s+1) for j in range(s+1)]

    @cache
    def solve(n):
        assert all(s <= z <= 32*s for z, s in zip(n, b))
        A, B, C, D = (weights(s, z) for s, z in zip(b, n))
        lifted = [None]
        for u in range(1, len(flats)):
            k = flats[u][0]
            m = r-k
            # RHS minus top term: (-X)^m - (-1)^m(1+...+X^m).
            h = (-1)**(m+1)*rep[m-1]
            for v, q, i, j, l, s in rows[u]:
                h += A[i]*B[j]*C[l]*D[s]*lifted[v][q]
            lifted.append([0]+[v*h for v in negC[1:k+1]])
        assert 0 < h < X**r
        coeff = [(h >> (W*i)) & (X-1) for i in range(r)]
        assert coeff == coeff[::-1]
        g = []
        for j in range((r-1)//2+1):
            v = coeff[j]
            g.append(v)
            for i in range(r-2*j):
                coeff[i+j] -= v*comb(r-1-2*j, i)
        assert not any(coeff) and g[0] > 0 and min(g) >= 0
        return tuple(g)
    return b, sorted(Counter(k for k, _ in flats).items()), solve

def primitive(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    content = gcd(*p)
    return [v//content for v in p]

def sturm_sequence(p):
    p = primitive(p)
    seq = [p]
    b = primitive([i*p[i] for i in range(1, len(p))])
    while b:
        seq.append(b)
        a = p[:]
        while len(a) >= len(b):
            shift = len(a)-len(b)
            f = a[-1] if b[-1] > 0 else -a[-1]
            a = [abs(b[-1])*v for v in a]
            for i, v in enumerate(b):
                a[shift+i] -= f*v
            a = primitive(a)
        p, b = b, [-v for v in a]
    return seq

def sturm(g):
    seq = sturm_sequence(g)
    p, d = seq[0], seq[-1]
    if len(d) > 1:
        a = p[:]
        q = [0]*(len(p)-len(d)+1)
        for k in reversed(range(len(q))):
            q[k], rem = divmod(a[k+len(d)-1], d[-1])
            assert rem == 0
            for i, v in enumerate(d):
                a[k+i] -= q[k]*v
        assert not any(a)
        seq = sturm_sequence(q)
    def variations(vals):
        signs = [v > 0 for v in vals if v]
        return sum(x != y for x, y in zip(signs, signs[1:]))
    return (len(p)-1, len(seq[0])-1,
            variations((-1)**(len(f)-1)*f[-1] for f in seq),
            variations(f[0] for f in seq))

def separators(gs):
    m = len(gs[0])-1
    grid = sorted({-j*Fraction(2)**e for j in (1, 3, 5, 7) for e in range(-20, 10)})
    best = [None]*m
    best[0] = (0, ())
    for z in grid:
        w = [z.numerator**i*z.denominator**(m-i) for i in range(m+1)]
        vals = [sum(x*y for x, y in zip(g, w)) for g in gs]
        for k in range(m-1, 0, -1):
            s = (-1)**(m-k)
            if best[k-1] and s*vals[0] > 0 and all(s*v >= 0 for v in vals):
                cost, prev = best[k-1]
                cand = (cost+abs(z.numerator).bit_length()+z.denominator.bit_length(),
                        prev+(z,))
                if best[k] is None or cand < best[k]:
                    best[k] = cand
    return tuple(map(str, best[-1][1])) if best[-1] else None

models = []
for a in ((1,2,1,3), (1,3,2,3)):
    b, counts, solve = cycle(a)
    models.append((a, b, solve))
    print("a, flat-type counts:", a, counts, flush=True)
    hist, gs = Counter(), []
    for idx, f in enumerate(product((1,4,32), repeat=4)):
        n = tuple(s*v for s, v in zip(b, f))
        g = solve(n)
        cert = sturm(g)
        hist[cert] += 1
        gs.append(g)
        if idx in (0, 20, 80) or cert[2]-cert[3] < cert[1]:
            print("a,n,G,(degG,degQ,V-inf,V0):", a, n, g, cert, flush=True)
    print("Sturm histogram:", dict(hist), "shared interior witnesses:", separators(gs),
          flush=True)

# Stronger test on the same two cycles: each chain's orbit multiplicity
# has degree at most b_i-1 in n_i, since its largest non-full subset in
# that class has at most b_i-1 elements. Interpolate in binom(n_i-b_i,k_i).
for a, b, solve in models:
    ids = list(product(*(range(s) for s in b)))
    T = {k: solve(tuple(s+i for s, i in zip(b, k))) for k in ids}
    for axis in range(4):
        U = {}
        for k in ids:
            j = k[axis]
            col = [T[k[:axis]+(i,)+k[axis+1:]] for i in range(j+1)]
            w = [(-1)**(j-i)*comb(j, i) for i in range(j+1)]
            U[k] = tuple(sum(v*y for v, y in zip(w, c)) for c in zip(*col))
        T = U
    n = tuple(32*s for s in b)
    from math import prod
    w = [prod(comb(z-s, i) for z, s, i in zip(n, b, k)) for k in ids]
    assert tuple(sum(v*y for v, y in zip(w, c)) for c in zip(*(T[k] for k in ids))) == solve(n)
    gs = [T[k] for k in ids]
    sep = separators(gs)
    print("All-population Newton test:", a, "basis size", len(gs),
          "nonzero vectors", sum(any(g) for g in gs), "interior witnesses", sep,
          flush=True)
    if sep:
        m = len(gs[0])-1
        weights = [[0]*m+[1]]
        for k, z in enumerate(map(Fraction, sep), 1):
            weights.append([(-1)**(m-k)*z.numerator**i*z.denominator**(m-i)
                            for i in range(m+1)])
        weights.append([1]+[0]*m)
        for w in weights:
            vals = [sum(v*y for v, y in zip(g, w)) for g in gs]
            print("signed Newton coefficients (constant,minimum,#zero):",
                  (vals[0], min(vals), vals.count(0)), flush=True)
```
