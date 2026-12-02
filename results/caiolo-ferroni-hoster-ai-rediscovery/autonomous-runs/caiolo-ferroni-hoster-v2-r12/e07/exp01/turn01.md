```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate
from math import comb, gcd, prod

def exact(a, b):
    v, r = divmod(a, b)
    assert r == 0
    return v

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def primitive(a):
    a = trim(a)
    if a:
        g = gcd(*a)
        a = [v // g for v in a]
    return a

def sturm(p):
    seq = [primitive(p[:])]
    if len(seq[0]) > 1:
        seq.append(primitive([i * p[i] for i in range(1, len(p))]))
    while len(seq[-1]) > 1:
        a, b = seq[-2][:], seq[-1]
        while len(a) >= len(b):
            shift = len(a) - len(b)
            u, v = abs(b[-1]), a[-1] * (1 if b[-1] > 0 else -1)
            a = [u * c for c in a]
            for i, c in enumerate(b):
                a[shift + i] -= v * c
            trim(a)
        if not a:
            break
        seq.append(primitive([-c for c in a]))
    return seq

def root_certificate(gamma):
    p = list(reversed(gamma))  # ascending powers of y
    assert p[-1] > 0
    zero = 0
    while not p[0]:
        zero += 1
        p.pop(0)
    seq = sturm(p)
    g = seq[-1]
    if len(g) > 1:
        a = primitive(p[:])
        quotient = [0] * (len(a) - len(g) + 1)
        while a:
            j = len(a) - len(g)
            assert j >= 0
            c = exact(a[-1], g[-1])
            quotient[j] = c
            for i, v in enumerate(g):
                a[i+j] -= c * v
            trim(a)
        seq = sturm(quotient)
    assert len(seq[-1]) == 1
    def variations(values):
        signs = [v > 0 for v in values if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    vminus = variations([a[-1] * (-1)**(len(a)-1) for a in seq])
    vzero = variations([a[0] for a in seq])
    vplus = variations([a[-1] for a in seq])
    return zero, len(seq[0])-1, (vminus, vzero, vplus)

def gamma_from_H(H):
    r = len(H) - 1
    assert H == H[::-1] and H[0] > 0
    a = H[:]
    gamma = []
    for i in range(r//2 + 1):
        g = a[i]
        gamma.append(g)
        for j in range(r-2*i + 1):
            a[i+j] -= g * comb(r-2*i, j)
    assert not any(a)
    return gamma

def experiment(q):
    neg = 1 if q % 4 == 1 else -1  # quadratic character of -1
    bottom = (0, 0, 1)
    def rank(T):
        return T[0] + T[1]

    @cache
    def gauss(n, j):
        if j == 0 or j == n:
            return 1
        return gauss(n-1, j-1) + q**j * gauss(n-1, j)

    @cache
    def witt(m, e):
        return m//2 - int(m % 2 == 0 and neg**(m//2) * e < 0)

    @cache
    def orth(m, e):
        g = m//2
        if not m:
            assert e == 1
            return 1
        if m % 2:
            return 2*q**(g*g)*prod(q**(2*i)-1 for i in range(1, g+1))
        return (2*q**(g*(g-1))*(q**g-neg**g*e)
                * prod(q**(2*i)-1 for i in range(1, g)))

    def singular_lines(m, e):
        assert m >= 2
        ans = exact(q**(m-1)-1, q-1)
        if m % 2 == 0:
            ans += neg**(m//2)*e*q**(m//2-1)
        return ans

    @cache
    def projections(m, e):
        # Subspaces X of a nondegenerate space, sorted by rad(X) and X/rad(X).
        out = []
        all_by_rank = [0] * (m+1)
        nt = 1
        for t in range(witt(m, e)+1):
            a, D = m-2*t, e*neg**t  # type of T-perp/T
            for u in range(a+1):
                for f in ((1, -1) if u else (1,)):
                    if u == a and f != D:
                        continue
                    N = nt * exact(orth(a, D), orth(u, f)*orth(a-u, D*f))
                    all_by_rank[t+u] += N
                    if u == 0 or witt(u, f) > 0:
                        out.append((t, u, f, N))
            if t < witt(m, e):
                nt = exact(nt*singular_lines(a, D), gauss(t+1, 1))
        assert all_by_rank == [gauss(m, i) for i in range(m+1)]
        return out

    @cache
    def below(T):
        h, m, e = T
        counts = defaultdict(int)
        for t, u, f, N in projections(m, e):
            for j in range(h+1):
                counts[j+t, u, f] += N*gauss(h, j)*q**((h-j)*(t+u))
        assert counts.pop(T) == 1
        return tuple(counts.items())

    @cache
    def grouped(T):
        sums = [[0]*(i+1) for i in range(rank(T))]
        for L, N in below(T):
            row = sums[rank(L)]
            for j, c in enumerate(bpoly(L)):
                row[j] += N*c
        return sums

    def fold(sums, k, dual):
        # For b_top use -C; for H add (-x)^gap, cancelling its last term.
        size = k+1-int(dual)
        diff = [0]*(size+1)
        for i in range(k):
            gap = k-i
            width = gap+1-int(dual)
            sign = 1 if gap % 2 else -1
            for j, c in enumerate(sums[i]):
                v = sign*c
                diff[j] += v
                diff[j+width] -= v
        return list(accumulate(diff[:-1]))

    @cache
    def bpoly(T):
        return fold(grouped(T), rank(T), False) if T != bottom else [1]

    def flag_check(T, k, gamma):
        # Evaluate Thm 4.9 at d+1 integers, independently of b and C.
        # Read each flag's ab-word: missing ranks contribute (a-b), selected
        # ranks b. An a must initiate an ab pair (weight z); a lone b weighs 1.
        for z in range(len(gamma)):
            ready, pending = 1, 0
            end, select = [], []
            for _ in range(k):
                end.append(ready)
                select.append(ready+pending)
                ready, pending = -ready-pending, z*ready
            @cache
            def through(U):
                if U == bottom:
                    return 1
                return sum(N*through(L)*select[rank(U)-rank(L)-1]
                           for L, N in below(U))
            value = sum(N*through(L)*end[k-rank(L)-1]
                        for L, N in below(T) if rank(L) < k)
            assert value == sum(g*z**i for i, g in enumerate(gamma)), (T,k,z)
            through.cache_clear()

    counts, profiles = Counter(), Counter()
    failures = 0
    for n in range(7, 25):
        first = {}
        for e in (1, -1):
            T = (0, n, e)
            w = witt(n, e)
            sums = grouped(T)
            whitney = Counter()
            for L, N in below(T):
                whitney[rank(L)] += N
            for k in range(5, n+1):
                H = fold(sums, k, True)
                gamma = gamma_from_H(H)
                if n % 2:
                    if e == 1:
                        first[k] = gamma
                    else:
                        assert gamma == first[k]
                zero, sf, V = root_certificate(gamma)
                d = (k-1)//2
                profiles[d, zero, sf, V] += 1
                region = ('k<w' if k<w else 'k=w' if k==w
                          else 'k=w+1' if k==w+1 else 'k>w+1')
                counts[region] += 1
                deficit = sf - (V[0]-V[1])
                sample = q == 3 and e == 1 and (
                    (n == 7 and k == 5) or (n == 12 and k in (5,6,7,8)))
                if deficit or sample:
                    flag_check(T, k, gamma)
                    print("DEFICIT" if deficit else "SAMPLE",
                          "q,n,det_character,k,w", (q,n,e,k,w),
                          "flats", [whitney[i] for i in range(k)]+[1],
                          "Q_desc", gamma, "zero_mult,sf_nonzero_degree,V",
                          (zero,sf,V), "flags_verified", flush=True)
                failures += int(deficit != 0)
    return counts, profiles, failures

total, profiles, failures = Counter(), Counter(), 0
for q in (3, 5, 7, 11):
    c, p, f = experiment(q)
    total.update(c)
    profiles.update(p)
    failures += f
    print("FIELD", q, "tested", sum(c.values()), "deficits", f, flush=True)
print("TOTAL", sum(total.values()), "Witt regions", dict(total), "deficits", failures)
print("PROFILE (d, zero multiplicity, square-free nonzero degree, Sturm variations):")
for key, count in sorted(profiles.items()):
    print(key, count)
```
