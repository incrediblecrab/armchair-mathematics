```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import accumulate
from math import comb, factorial, prod
from time import monotonic

def partitions(n, top=None):
    if not n:
        yield ()
        return
    for a in range(min(n, top or n), 0, -1):
        for tail in partitions(n-a, a):
            yield (a,) + tail

def dominates(mu, eta):
    return all(a >= b for a, b in zip(accumulate(mu + (0,)*len(eta)),
                                      accumulate(eta)))

def operator_row(eta):
    # Multiply the finite-variable Macdonald operator by the Vandermonde.
    # A permutation p contributes b_i=eta_i+p_i-i and weight
    # sign(p) * sum_i q^b_i t^(L-1-p_i) to [s_eta]D m_sort(b).
    L = len(eta)
    M, H = Counter(), defaultdict(Counter)
    p, b = [0]*L, [0]*L
    def visit(i, mask, sign):
        if i < 0:
            beta = tuple(sorted(filter(None, b), reverse=True))
            if beta != eta:
                M[beta] += sign
                for v, w in zip(b, p):
                    H[beta][v, L-1-w] += sign
            return
        avail = mask & ~((1 << max(0, i-eta[i]))-1)
        while avail:
            bit = avail & -avail
            avail -= bit
            w = bit.bit_length()-1
            p[i], b[i] = w, eta[i]+w-i
            parity = ((bit-1) & ~mask).bit_count() % 2
            visit(i-1, mask-bit, -sign if parity else sign)
    visit(L-1, (1 << L)-1, 1)
    out = []
    for beta, terms in H.items():
        assert beta > eta
        m = M[beta]
        for i, v in enumerate(eta):
            terms[v, L-1-i] -= m
        out.append((beta, m, [(a,j,k) for (a,j),k in terms.items() if k]))
    return out

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return out

class Witness(Exception):
    pass

def certify(mu, lam, b, stats):
    n = sum(mu)
    h = n-1
    A, B = min(c for j,c in b), max(c for j,c in b)
    J, K = min(j for j,c in b), max(j for j,c in b)
    D = B-A+2

    @lru_cache(None)
    def profile(d):
        lo, hi = J*d+A, K*d+B
        v = [0]*(hi-lo+n+1)
        for (j,c), z in b.items():
            v[j*d+c-lo] += z
        for _ in range(n):
            v = list(accumulate(v))
        assert not any(v[-n:]), ("right tail", mu, lam, d)
        if min(v) < 0:
            m = lo + next(i for i,x in enumerate(v) if x < 0)
            exact = sum(z*comb(m-j*d-c+h,h) for (j,c),z in b.items()
                        if j*d+c <= m)
            assert exact == v[m-lo] < 0
            raise Witness((mu, lam, d, m, exact, sorted(b.items())))
        return lo, v

    def value(d,m):
        lo, v = profile(d)
        i = m-lo
        return v[i] if 0 <= i < len(v) else 0

    for d in range(1, D):
        profile(d)
        stats["small_d_profiles"] += 1
    # n zero-tail specializations suffice: numerator derivatives of order
    # l<n at u=1 are polynomials in d of degree at most l.
    for d in range(D,D+n):
        profile(d)

    def line(f):
        for shift in range(13):
            v = [f(shift+i) for i in range(n)]
            if min(newton(v)) >= 0:
                stats["line_origin_shifts"] += shift
                return True
            # The point removed on each shift was checked in profile().
        return False

    failures = []
    for j in range(J,K+1):
        for c in range(A,B+1):
            stats["strip_roots"] += 1
            if not line(lambda x: value(D+x, j*(D+x)+c)):
                failures.append(("strip",j,c))
    for j in range(J,K):
        stats["gap_roots"] += 1
        def f(s,r):
            d = D+s+r
            return value(d, j*d+B+1+s)
        for a in range(13):
            rows = [newton([f(a+i,a+k) for k in range(n-i)])
                    for i in range(n)]
            if all(min(newton([rows[i][k] for i in range(n-k)])) >= 0
                   for k in range(n)):
                stats["cone_origin_shifts"] += a
                break
            if (not line(lambda x: f(a,a+x)) or
                not line(lambda x: f(a+1+x,a))):
                failures.append(("gap_boundary",j,a))
                break
        else:
            failures.append(("gap_core",j,13))
    profile.cache_clear()
    return failures

def experiment(max_n=12, budget=235):
    start = monotonic()
    for n in range(1,max_n+1):
        parts = list(partitions(n))
        rows = {eta: operator_row(eta) for eta in parts}
        # (2.5): at most n! fillings per fixed monomial, 2^n signings,
        # and at most n! terms in Schur extraction by an alternant.
        bound = 2**n * factorial(n)**2
        bits = bound.bit_length()+1
        base = 1 << bits
        stats, unresolved = Counter(), []
        for imu, mu in enumerate(parts):
            if monotonic()-start > budget:
                print("PARTIAL", n, "completed sources", imu, "of", len(parts),
                      dict(stats), "unresolved examples", unresolved[:3], flush=True)
                return
            # maj on mu' is at most sum_i binom(mu_i,2), so no two
            # bivariate monomials alias under t=base^W, q=base.
            W = 1+sum(comb(v,2) for v in mu)
            def power(a,j):
                return 1 << (bits*(a+W*j))
            diag = prod(1-power(v-1-x, 1+sum(w>x for w in mu[i+1:]))
                        for i,v in enumerate(mu) for x in range(v))
            mono = {mu:diag}
            for eta in parts[imu:]:
                if not dominates(mu,eta):
                    continue
                L = len(eta)
                if eta == mu:
                    schur = diag
                else:
                    num = corr = 0
                    for beta, m, terms in rows[eta]:
                        v = mono.get(beta,0)
                        if v:
                            num += v*sum(k*power(a,j) for a,j,k in terms)
                            corr += m*v
                    pivot = sum(power(v,L-1-i)-power(w,L-1-i)
                                for i,(v,w) in enumerate(zip(mu+(0,)*L,eta)))
                    schur, rem = divmod(num,pivot)
                    assert rem == 0
                    mono[eta] = schur-corr
                if mu == (3,1) and eta == (2,2):
                    q,t = base,base**W
                    assert schur == (1-t)**2*(q-t)*(1-q*t)*(1+q*t)
                if not schur:
                    stats["identically_zero_dominated"] += 1
                    continue
                b = {}
                z, e = schur, 0
                while z:
                    digit = z & (base-1)
                    if digit > base//2:
                        digit -= base
                    assert abs(digit) <= bound
                    if digit:
                        j,a = divmod(e,W)
                        assert j <= n+sum(i*v for i,v in enumerate(mu))
                        b[j,n-a] = digit
                    z, e = (z-digit) >> bits, e+1
                failures = certify(mu,eta,b,stats)
                if failures:
                    stats["unresolved_pairs"] += 1
                    unresolved.append((mu,eta,failures[:3]))
                else:
                    stats["all_d_nonzero_numerator_pairs"] += 1
                if mu == (3,2) and eta == (2,2,1):
                    print("REBUILD example: (j,c,b_jc)",
                          sorted((j,c,v) for (j,c),v in b.items()),
                          "uncertified regions", failures, flush=True)
        stats["triangular_zeros"] = sum(not dominates(mu,eta)
                                        for mu in parts for eta in parts)
        print("COMPLETE DEGREE", n, dict(stats), "unresolved examples",
              unresolved[:3], "seconds", round(monotonic()-start,1), flush=True)

try:
    experiment()
except Witness as w:
    print("NEGATIVE FULL COEFFICIENT: (mu,lambda,d,m,[u^m]C_d,b)", w.args[0])
```
