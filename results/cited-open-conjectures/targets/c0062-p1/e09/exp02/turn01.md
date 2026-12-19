```python
from collections import Counter
from itertools import permutations
from math import comb, factorial
import sympy as sp

t, x = sp.symbols("t x")

def upper_edge(r):
    lam = (2*r + 1, r + 1, r - 2, 0)
    mu = (r + 1, r, r, r - 1)
    n = sum(lam)
    delta = sum(i*(b-a) for i, (a, b) in enumerate(zip(lam, mu)))
    assert delta == 3*r and len(set(lam)) == 4

    # In (4.3), multiply the Weyl symmetrization of P_lambda(t) by
    # Delta_{1/t}. For y=z_j/z_i, an inverted pair contributes exactly t;
    # every other pair contributes (1-t*y)/(1-y/t).
    terms = Counter()
    for w in permutations(range(4)):
        cap = tuple(sum(lam[w[i]] - mu[i] for i in range(k)) for k in (1, 2, 3))
        if min(cap) < 0:
            continue
        edges = [(i, j) for i in range(4) for j in range(i+1, 4) if w[i] < w[j]]
        inv = 6 - len(edges)

        def flows(e, rem, total, support):
            if e == len(edges):
                if not any(rem):
                    shift = delta + inv - total
                    assert shift >= 0
                    terms[shift, support] += 1
                return
            i, j = edges[e]
            for h in range(min(rem[i:j]) + 1):
                rest = tuple(v - h if i <= a < j else v for a, v in enumerate(rem))
                flows(e+1, rest, total+h, support+(h > 0))

        flows(0, cap, 0, 0)

    # S=t^delta*b(1/t,t); R=(1-t)^3*S uses the original denominator (1-t)^n.
    S = sp.Poly(sum(c*t**a*(1-t*t)**s for (a, s), c in terms.items()), t)
    R = S * sp.Poly((1-t)**3, t)
    L = R.degree()
    ri = [int(R.nth(i)) for i in range(L+1)]

    def coeff(j):
        return sum(ri[i]*comb(j-i+n-1, n-1) for i in range(min(j, L)+1))

    # Integer polynomial equal to (n-1)!*[t^j]U for j >= deg R.
    tail = sp.Poly(0, x)
    for i, v in enumerate(ri):
        if v:
            p = sp.Poly(v, x)
            for h in range(1, n):
                p *= sp.Poly(x+h-i, x)
            tail += p
    assert all(tail.eval(j) == factorial(n-1)*coeff(j) for j in (L, L+1))
    prefix = [coeff(j) for j in range(L)]
    roots = tail.intervals(inf=L, eps=sp.Rational(1, 8))

    # Independent sign check of the coefficient extraction: each collected
    # term becomes c*t^a*(1+t)^s/(1-t)^(n-3-s) after normalization.
    assert all(n-3-s >= 1 for a, s in terms)
    assert any(a == 0 for a, s in terms)
    def positive_sum(j):
        return sum(c*comb(s, h)*comb(j-a-h+n-4-s, n-4-s)
                   for (a, s), c in terms.items() if a <= j
                   for h in range(min(s, j-a)+1))
    assert all(positive_sum(j) == coeff(j) for j in range(L+tail.degree()+2))

    print("r =", r, "lambda =", lam[:3], "mu =", mu,
          "D =", sum(comb(a, 2) for a in lam), "* k +", sum(i*b for i,b in enumerate(mu)))
    print("flow counts by support =", sorted((s, sum(v for (a,h),v in terms.items() if h == s))
                                             for s in {h for a,h in terms}))
    print("S ascending =", list(reversed(S.all_coeffs())))
    print("deg R =", L, "tail degree =", tail.degree(), "first 6 coefficients =", prefix[:6])
    print("prefix minimum =", min(prefix), "negative offsets =", [j for j,v in enumerate(prefix) if v < 0])
    print("isolated tail roots on [deg R,infinity) =", roots, "coefficient at deg R =", coeff(L))

for r in (4, 5, 6):
    upper_edge(r)
```
