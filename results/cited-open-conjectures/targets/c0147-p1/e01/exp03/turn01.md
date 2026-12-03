```python
from collections import Counter
from functools import cache
from itertools import accumulate, permutations, product
from math import comb, factorial
import sympy as S

def alternant_terms(mu, lam):
    delta = (3, 2, 1, 0)
    contents = Counter()
    for p in permutations(delta):
        beta = tuple(l + d - v for l, d, v in zip(lam, delta, p))
        if min(beta) >= 0:
            inv = sum(p[i] < p[j] for i in range(4) for j in range(i+1, 4))
            contents[tuple(sorted(beta, reverse=True))] += (-1)**inv

    @cache
    def remove_strip(big, amount):
        choices = [range(lo, hi+1) for lo, hi in zip(big[1:] + (0,), big)]
        return [s for s in product(*choices) if sum(s) == sum(big)-amount]

    @cache
    def psi(big, small):
        # Exponents of the factors (1-q^a t^b) in (22).
        e = Counter()
        for i, w in enumerate(small):
            if w == big[i]:
                continue
            for c in range(1, w+1):
                u = sum(v >= c for v in small[i+1:])
                v = sum(vv >= c for vv in big[i+1:])
                if u == v:
                    a, z = w-c, big[i]-c
                    e.update([(a, u+1), (z+1, v)])
                    e.subtract([(a+1, u), (z, v+1)])
        return e

    cell = Counter((w-c, 1+sum(v >= c for v in mu[i+1:]))
                   for i, w in enumerate(mu) for c in range(1, w+1))
    terms = Counter()
    def descend(big, beta, factors, sign):
        if not beta:
            assert not any(big)
            key = tuple(sorted((a, b, m) for (a, b), m in factors.items() if m))
            terms[key] += sign
            return
        for small in remove_strip(big, beta[-1]):
            e = factors.copy()
            e.update(psi(big, small))
            descend(small, beta[:-1], e, sign)

    for beta, sign in contents.items():
        if sign:
            descend(mu, beta, cell, sign)
    return {key: v for key, v in terms.items() if v}

def specialize(terms, k, degree):
    # All denominators have constant term 1; truncated division is exact.
    result = [0]*(degree+1)
    for key, weight in terms.items():
        exps = Counter()
        for a, b, m in key:
            exps[a+k*b] += m
        u = [1] + [0]*degree
        for e, m in exps.items():
            assert e > 0
            for _ in range(max(0, m)):
                for i in range(degree, e-1, -1):
                    u[i] -= u[i-e]
            for _ in range(max(0, -m)):
                for i in range(e, degree+1):
                    u[i] += u[i-e]
        for i, v in enumerate(u):
            result[i] += weight*v
    return result

def specialize_decoded(F, k, degree):
    u = [0]*(degree+1)
    for (a, b), v in F.items():
        u[a+b*k] += v
    return u

X = S.Symbol("x")
def test(r):
    mu, lam = (r, 3, 1, 0), (r-2, 3, 2, 1)
    n = sum(mu)
    A = sum(comb(w, 2) for w in mu)
    B = n + sum(i*w for i, w in enumerate(mu))
    K = A+1
    terms = alternant_terms(mu, lam)
    raw = specialize(terms, K, A+K*B)
    F = {(e % K, e // K): v for e, v in enumerate(raw) if v}
    assert F and all(F.get((A-a, B-b), 0) == (-1)**n*v for (a,b),v in F.items())
    assert specialize_decoded(F, 2, A+2*B+3) == specialize(terms, 2, A+2*B+3)
    assert not any(specialize_decoded(F, 1, A+B))

    def normalized(k):
        u = specialize_decoded(F, k, A+k*B)
        for _ in range(n):
            u = list(accumulate(u))
        assert not any(u[-n:]) and u[:-n] == u[:-n][::-1]
        return u

    samples = [normalized(k) for k in range(K, K+n)]
    check_k = 2*K+n
    independent = normalized(check_k)
    scale = factorial(n-1)
    falling = [[1]]
    for i in range(n-1):
        p = falling[-1]
        falling.append([u-i*v for u,v in zip([0]+p, p+[0])])

    counts = Counter()
    worst = min((v, b, a) for (a,b),v in F.items())
    example = None
    certificates = []
    for j in range(B+1):
        for h in range(A+1):
            counts["rays"] += 1
            vals = [u[j*(K+i)+h] for i,u in enumerate(samples)]
            diffs = []
            while vals:
                diffs.append(vals[0])
                vals = [v-u for u,v in zip(vals, vals[1:])]
            assert sum(v*comb(check_k-K, i) for i,v in enumerate(diffs)) == independent[j*check_k+h]
            if (F.get((h,j), 0), j, h) == worst:
                example = (j, h, worst[0], diffs)
            if F.get((h,j), 0) < 0:
                counts["negative_entry"] += 1
            if min(diffs) >= 0:
                counts["nonnegative_Newton_vector"] += 1
            if not any(diffs):
                counts["identically_zero"] += 1
                continue

            # P(x) = (n-1)! times the ray polynomial at k=K+x.
            coeff = [0]*n
            for i, v in enumerate(diffs):
                for m, z in enumerate(falling[i]):
                    coeff[m] += v*(scale//factorial(i))*z
            P = S.Poly.from_list(coeff[::-1], X, domain=S.ZZ)
            roots = P.intervals(inf=0, eps=S.Rational(1,4)) if P.degree() else []
            counts["nonzero_rays_with_nonnegative_real_root"] += bool(roots)
            # One integer on each inhabited root-free interval suffices.
            candidates = {0}
            for (lo, hi), mult in roots:
                candidates.update(range(max(0, int(S.floor(lo))-1), int(S.ceiling(hi))+2))
            bad = next((x for x in sorted(candidates) if P.eval(x) < 0), None)
            if bad is not None:
                k = K+bad
                d = j*k+h
                v = sum(c*comb(n-1+d-a-b*k, n-1)
                        for (a,b),c in F.items() if a+b*k <= d)
                assert v*scale == P.eval(bad) and v < 0
                counts["negative_integer_ray"] += 1
                certificates.append((mu[:3], lam, k, d, v, A+k*B-n-d))

    print("r,n,A,B =", (r,n,A,B), "nonzero numerator terms =", len(F),
          "counts =", dict(sorted(counts.items())), flush=True)
    print("most negative numerator entry: (j,h,f_hj,forward differences at A+1) =",
          example, "counterexamples =", certificates[:3], flush=True)

for r in (5, 6, 7):
    test(r)
```
