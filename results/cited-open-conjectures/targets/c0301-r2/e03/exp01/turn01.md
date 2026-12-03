```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter

def boundaries(k):
    for a, b, c in product(range(k + 1), repeat=3):
        if len({a, b, c} - {0}) < 2:
            continue
        for u in range(1, k - a - b - c):
            yield (u, a, b, c, k - a - b - c - u)

def digit_width(N):
    # Every partial-array coefficient is bounded by the unrestricted count.
    p = [1] + [0] * N
    for d in range(1, N + 1):
        for _ in range(3 if d % 2 else 4):
            for w in range(d, N + 1):
                p[w] += p[w - d]
    return max(p).bit_length()

def after(s, r, h):
    # r is zero-based. Row 7 has no successor on the next diagonal.
    if r == 6:
        return (0,) + s[:6]
    return s[:r] + (h,) + s[r+1:]

def base(s, r):
    return max(s[r], s[r-1] if r else 0)

def suffixes(k, N, W):
    # All seven vertices exist after diagonal 3. At the start of a
    # diagonal the previous first six heights are weakly increasing.
    start = [(0,) + h for h in combinations_with_replacement(range(k+1), 6)]
    states = start
    layers = []
    for r in range(7):
        idx = {s: a for a, s in enumerate(start)} if r == 6 else {}
        edges = []
        for s in states:
            h = base(s, r)
            edges.append(tuple(idx.setdefault(after(s, r, v), len(idx))
                               for v in range(h, k+1)))
        layers.append(edges)
        states = list(idx)
    assert states == start

    # Store coefficient of q^d in digit N-d: right shift multiplies by
    # q and simultaneously truncates, without any modular arithmetic.
    val = [1 << (W*N)] * len(start)
    for j in range((N+6)//2, 3, -1):
        for r in reversed(range(7)):
            i = 2*j - r
            cap = min(k, N//i)
            shift = W*i
            edges = layers[r]
            if cap == 0:
                val = [val[e[0]] for e in edges]
            elif cap == 1:
                val = [val[e[0]] + ((val[e[1]] >> shift) if len(e)>1 else 0)
                       for e in edges]
            else:
                prev = []
                for e in edges:
                    last = min(len(e)-1, cap)
                    z = val[e[last]]
                    for f in range(last-1, -1, -1):
                        z = val[e[f]] + (z >> shift)
                    prev.append(z)
                val = prev

    digit = (1 << W) - 1
    return {s: sum(((z >> (W*(N-d))) & digit) << (W*d) for d in range(N+1))
            for s, z in zip(start, val)}

def array_coeffs(t, N, W, tail):
    k = sum(t)
    mask = (1 << (W*(N+1))) - 1
    D = {(0,)*7: 1}
    for j in range(4):
        for r in range(7):
            i = 2*j-r
            E = {}
            for s, p in D.items():
                h = base(s, r)
                if i < -1:
                    choices = ((0, 0),)
                elif i <= 0:
                    f = (t[(r+1)//2] if i == -1 else
                         t[0] if r == 0 else t[4] if r == 6 else 0)
                    choices = ((h+f, 0),) if h+f <= k else ()
                else:
                    choices = ((h+f, W*i*f) for f in range(k-h+1))
                for v, shift in choices:
                    u = after(s, r, v)
                    E[u] = E.get(u, 0) + ((p << shift) & mask)
            D = E
    z = sum(p * tail[s] for s, p in D.items()) & mask
    digit = (1 << W) - 1
    return [(z >> (W*d)) & digit for d in range(N+1)]

def product_coeffs(t, N):
    M = 2*sum(t)+8
    lam = [sum(t[i:]) for i in range(5)]
    residues = Counter()
    for i, j in combinations(range(1, 5), 2):
        for a in (lam[i]-lam[j]+j-i, lam[i]+lam[j]+9-i-j):
            assert 0 < a < M
            residues.update((a, M-a))
    p = [1] + [0]*N
    for d in range(1, N+1):
        e = residues[d % M] + 4*(d % M == 0) - 3 - (d % 2 == 0)
        if e > 0:
            for _ in range(e):
                for w in range(N, d-1, -1):
                    p[w] -= p[w-d]
        else:
            for _ in range(-e):
                for w in range(d, N+1):
                    p[w] += p[w-d]
    return p

def run():
    samples = {}
    total = 0
    for k in (5, 6):
        M = 2*k+8
        N = 4*M
        W = digit_width(N)
        tail = suffixes(k, N, W)
        cases = list(boundaries(k))
        assert len(cases) == (6 if k == 5 else 21)
        for t in cases:
            lhs = array_coeffs(t, N, W, tail)
            rhs = product_coeffs(t, N)
            for d, (a, b) in enumerate(zip(lhs, rhs)):
                if a != b:
                    print("FIRST DISPUTED WEIGHT", t, d, "array", a, "product", b,
                          flush=True)
                    return
            if t in ((1,2,0,1,1), (1,2,1,0,1), (1,2,1,1,1)):
                samples[t] = lhs
                print("boundary", t, "degrees", [M,2*M,3*M,4*M],
                      "both sides", lhs[M::M], flush=True)
        total += len(cases)*(N+1)
        print("level", k, "boundaries", len(cases), "degrees 0 through", N,
              "mismatches", 0, flush=True)
    a, b = samples[(1,2,0,1,1)], samples[(1,2,1,0,1)]
    print("first separated vs adjacent difference (degree, separated, adjacent):",
          next(((d, x, y) for d, (x, y) in enumerate(zip(a,b)) if x != y), None))
    print("total exact comparisons", total, "mismatches", 0)

run()
```
