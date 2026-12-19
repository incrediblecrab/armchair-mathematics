```python
from collections import Counter
from functools import cache
from itertools import permutations, product

def test(m):
    mu = (2*m-2, m+2, m)
    targets = [(m, m, m, m), (m+1, m, m, m-1)]
    delta = (3, 2, 1, 0)

    def hooks(rho, i, j):
        # Zero-based row from bottom; one-based column.
        a = rho[i] - j
        l = sum(r >= j for r in rho[i+1:])
        return a + 2*(l+1), a + 1 + 2*l

    L = [hooks(mu, i, j)[0]
         for i, r in enumerate(mu) for j in range(1, r+1)]
    D = sum(e-1 for e in L)
    T = D + 4
    zero = (0,) * (T+1)
    one = (1,) + zero[1:]

    def apply(v, factors):
        # Multiply by product_e (1-q^e)^factors[e] in Z[q]/(q^(T+1)).
        a = list(v)
        for e, h in factors:
            if h > 0:
                for _ in range(h):
                    for d in range(T, e-1, -1):
                        a[d] -= a[d-e]
            elif h < 0:
                for _ in range(-h):
                    for d in range(e, T+1):
                        a[d] += a[d-e]
        return a

    @cache
    def branching_factors(rho, nu):
        # psi_{rho/nu} = product_{s in R\C} b_nu(s)/b_rho(s).
        inner = nu + (0,) * (len(rho)-len(nu))
        changed_cols = {j for r, u in zip(rho, inner)
                        for j in range(u+1, r+1)}
        factors = Counter()
        for i, (r, u) in enumerate(zip(rho, inner)):
            if r == u:
                continue
            for j in range(1, u+1):
                if j not in changed_cols:
                    A, B = hooks(nu, i, j)
                    C, E = hooks(rho, i, j)
                    factors[A] += 1
                    factors[B] -= 1
                    factors[C] -= 1
                    factors[E] += 1
        return tuple((e, h) for e, h in factors.items() if h)

    @cache
    def predecessors(rho, removed, variables_left):
        ranges = [range(lo, hi+1)
                  for hi, lo in zip(rho, rho[1:]+(0,))]
        return tuple(tuple(u for u in row if u)
                     for row in product(*ranges)
                     if sum(row) == sum(rho)-removed
                     and not any(row[variables_left:]))

    @cache
    def monomial(rho, weight):
        assert sum(rho) == sum(weight)
        if len(rho) > len(weight) or any(
            sum(weight[:i]) > sum(rho[:i]) for i in range(1, len(weight)+1)
        ):
            return zero
        if rho == weight:
            return one
        acc = [0] * (T+1)
        for nu in predecessors(rho, weight[-1], len(weight)-1):
            v = monomial(nu, weight[:-1])
            if v != zero:
                term = apply(v, branching_factors(rho, nu))
                acc = [a+b for a, b in zip(acc, term)]
        return tuple(acc)

    norm = Counter(L)
    norm[1] -= sum(mu)
    for lam in targets:
        signed = Counter()
        for p in permutations(range(4)):
            w = tuple(lam[i]+delta[i]-delta[p[i]] for i in range(4))
            if min(w) >= 0:
                inversions = sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4))
                signed[tuple(sorted((u for u in w if u), reverse=True))] += (-1)**inversions
        v = [0] * (T+1)
        for w, sign in signed.items():
            if sign:
                v = [a+sign*b for a, b in zip(v, monomial(mu, w))]
        full = apply(v, norm.items())
        assert not any(full[D+1:]), (mu, lam, "nonzero tail")
        f = full[:D+1]
        assert f == f[::-1], (mu, lam, "reciprocity failed")
        nz = [d for d, c in enumerate(f) if c]
        neg = [(mu, lam, 2, d, c) for d, c in enumerate(f) if c < 0]
        print(dict(mu=mu, lam=lam, k=2, D=D, negative=neg,
                   support=(nz[0], nz[-1]) if nz else None, nonzero=len(nz),
                   leading=f[nz[0]:nz[0]+5] if nz else [],
                   min_positive=min((c for c in f if c > 0), default=None),
                   center=f[D//2], peak=max(f), F_at_1=sum(f),
                   weakly_increasing_to_center=all(f[d-1] <= f[d] for d in range(1,D//2+1))),
              flush=True)

for m in (5, 6, 7):
    test(m)
```
