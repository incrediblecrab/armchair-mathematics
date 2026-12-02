```python
from collections import Counter
from math import factorial, prod

import sympy as sp


def is_partition(a):
    # The finite tuple is followed by infinitely many zeros.
    return (all(type(x) is int and x >= 0 for x in a)
            and all(x >= y for x, y in zip(a, a[1:])))


def partitions(n, cap):
    if n == 0:
        yield ()
    else:
        for first in range(min(n, cap), 0, -1):
            for tail in partitions(n - first, first):
                yield (first,) + tail


def main():
    lam, mu = (3, 1), (1, 1, 1, 1)
    n = sum(lam)
    length = sum(x >= 1 for x in lam)  # Height of the first column.
    gaps = tuple(x - y for x, y in zip(lam[:length], lam[1:length]))
    gaps_ok = all(d >= 2 for d in gaps)
    print(f"lambda={lam}, partition={is_partition(lam)}, size={n}, length={length}")
    print(f"Required gaps={gaps}, all >= 2: {gaps_ok}")
    if not (is_partition(lam) and gaps_ok):
        print("VERDICT: DOES-NOT-REFUTE")
        return

    print(f"mu={mu}, partition={is_partition(mu)}, size={sum(mu)}, "
          f"length={sum(x >= 1 for x in mu)} (no target length restriction)")
    if not is_partition(mu) or sum(mu) != n:
        print("The proposed target is not a degree-matched Schur index.")
        print("VERDICT: UNDECIDED")
        return

    q, u, t = sp.symbols("q u t")
    parts = list(partitions(n, n))
    lower = [a for a in parts if a != lam and
             all(sum(a[:k]) <= sum(lam[:k]) for k in range(1, n + 1))]
    rows = lower + [lam]

    # Newton's recurrence for h_k in the power sums, then Jacobi-Trudi for s_a.
    p = sp.symbols(f"p1:{n + 1}")
    h = [sp.Integer(1)]
    for k in range(1, n + 1):
        h.append(sp.expand(sum(p[r - 1] * h[k - r] for r in range(1, k + 1)) / k))

    powers = [tuple(a.count(r) for r in range(1, n + 1)) for a in parts]
    schurs = []
    for a in rows:
        jt = sp.Matrix([[h[v + j - i] if v + j >= i else 0
                         for j in range(len(a))] for i, v in enumerate(a)])
        s = sp.Poly(jt.det(), *p, domain=sp.QQ)
        schurs.append([s.coeff_monomial(e) for e in powers])

    # The Hall-Littlewood scalar product is diagonal on power sums.
    weights = []
    for a in parts:
        z = prod(r**m * factorial(m) for r, m in Counter(a).items())
        weights.append(sp.Integer(z) / prod(1 - u**r for r in a))
    S = sp.Matrix(schurs)
    G = (S * sp.diag(*weights) * S.T).applyfunc(sp.cancel)

    # By unitriangularity, the strictly lower P's span the lower Schurs.
    # Solve <s_lambda + sum_a c_a s_a, s_b>_u = 0 for every lower b.
    coeff = dict.fromkeys(parts, sp.Integer(0))
    coeff[lam] = sp.Integer(1)
    k = len(lower)
    if k:
        solution = -G[:k, :k].inv() * G[:k, k]
        coeff.update((a, sp.cancel(c)) for a, c in zip(lower, solution, strict=True))

    negative = []
    for a in parts:
        poly = sp.Poly(coeff[a].subs(u, -t), t, domain=sp.ZZ)
        print(f"[s_{a}] P_{lam}(-t) = {poly.as_expr()}")
        negative.extend((a, degree, c) for (degree,), c in poly.terms() if c < 0)

    claimed = (q - u) * (q**2 - u) * (1 + q + q**2 + u)
    specialized = sp.expand(claimed.subs(q, 0).subs(u, -t))
    matches = sp.expand(coeff[mu].subs(u, -t) - specialized) == 0
    print(f"Claimed coefficient at q=0, u=-t: {specialized}; matches: {matches}")
    for a, degree, c in negative:
        print(f"Negative coefficient of t^{degree} s_{a}: {c}")
    print("VERDICT: REFUTES" if negative else "VERDICT: DOES-NOT-REFUTE")


if __name__ == "__main__":
    main()
```
