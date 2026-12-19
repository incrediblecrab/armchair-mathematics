```python
from functools import cache
from math import factorial, prod

try:
    from gmpy2 import mpz
except ImportError:
    mpz = int

def partitions(e, slots, cap):
    if e == 0:
        yield (0,) * slots
    elif slots:
        for h in range(min(e, cap), (e + slots - 1) // slots - 1, -1):
            for tail in partitions(e - h, slots - 1, h):
                yield (h,) + tail

def determinants(f):
    # Rows are 0,...,len(K)-2,i. Share the bordered Bareiss minors.
    @cache
    def det(K, i):
        if not K:
            return 1
        if len(K) == 1:
            return f[i + K[0]]
        h = len(K) - 2
        C = K[:-2]
        U, V = K[:-1], C + K[-1:]
        num = det(U, h) * det(V, i) - det(V, h) * det(U, i)
        q, rem = divmod(num, det(C, h - 1))
        assert rem == 0
        return q
    return det

def independent_coefficient(K, k):
    # Direct product in Z[t]/(t^(k+1)), then signed subset expansion.
    r = len(K)
    f = []
    for n in range(r + K[-1]):
        p = [1] + [0] * k
        for h in range(1, n + 1):
            for j in range(min(k, h), 0, -1):
                p[j] = h * p[j] + (n + 1 - h) * p[j-1]
            p[0] *= h
        f.append(p)
    dp = {0: [1] + [0] * k}
    for i in range(r):
        nxt = {}
        for mask, a in dp.items():
            for j, col in enumerate(K):
                bit = 1 << j
                if mask & bit:
                    continue
                sign = -1 if (mask >> (j + 1)).bit_count() % 2 else 1
                b = f[i + col]
                c = nxt.setdefault(mask | bit, [0] * (k + 1))
                for u, au in enumerate(a):
                    for v in range(min(i + col, k - u) + 1):
                        c[u+v] += sign * au * b[v]
        dp = nxt
    return dp[(1 << r) - 1][k]

def search(r):
    E = 20
    Smax = r * (r - 1) + E
    N = 2 * (r - 1) + E
    width = (2 * factorial(r) * (N + 1)**Smax).bit_length()
    B = 1 << width
    t = mpz(B)
    det = determinants([prod(h + (n + 1 - h)*t for h in range(1, n+1))
                        for n in range(N+1)])
    det1 = determinants([(n+1)**n for n in range(N+1)])
    expected = [1] + [0] * E
    for part in range(1, r+1):
        for e in range(part, E+1):
            expected[e] += expected[e-part]

    shapes = tested = nonrect = zeros = nonincreasing = 0
    best = best_nonrect = None
    for e in range(E+1):
        S = r * (r-1) + e
        seen = set()
        for nu in partitions(e, r, e):
            K = tuple(j + d for j, d in enumerate(reversed(nu)))
            assert K not in seen and sum(K) + r*(r-1)//2 == S
            seen.add(K)
            z = int(det(K, r-1))
            coeff = []
            for k in range(S+1):
                d = z & (B-1)
                if d >= B//2:
                    d -= B
                coeff.append(d)
                z = (z-d) >> width
            assert z == 0 and coeff == coeff[::-1]
            assert coeff[0] == (prod(factorial(c) for c in K)
                                * prod(v-u for j,v in enumerate(K) for u in K[:j]))
            assert sum(coeff) == det1(K, r-1)

            irregular = len(set(nu) - {0}) > 1
            shapes += 1
            nonrect += irregular
            for k in range(2, S//2 + 1):
                d = coeff[k]
                tested += 1
                if d < 0:
                    independent = independent_coefficient(K, k)
                    assert independent == d
                    print("NEGATIVE", dict(I=tuple(range(r)), K=K, nu=nu,
                          e=e, S=S, k=k, coefficient=d, independent=independent),
                          flush=True)
                    return False
                zeros += d == 0
                nonincreasing += d <= coeff[k-1]
                item = (d, e, K, k)
                if best is None or item < best:
                    best = item
                if irregular and (best_nonrect is None or item < best_nonrect):
                    best_nonrect = item
            assert coeff[0] > 0 and coeff[1] > 0
        assert len(seen) == expected[e]
    print(dict(r=r, e="0..20", base_bits=width, shapes=shapes,
               nonrectangular=nonrect, tested=tested, zeros=zeros,
               nonincreasing_steps=nonincreasing, minimum=best,
               minimum_nonrectangular=best_nonrect), flush=True)
    det.cache_clear()
    det1.cache_clear()
    return True

for r in range(5, 10):
    if not search(r):
        break
```
