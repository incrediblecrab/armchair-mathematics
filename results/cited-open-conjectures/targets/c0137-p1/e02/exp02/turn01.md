```python
from collections import Counter
from itertools import combinations, product
from functools import lru_cache
import numpy as np
import sympy as sp

B = 10000
x = sp.Symbol("x")
P = list(map(int, sp.primerange(3, B + 1)))
semis = [(a, b, (a-1)*(b-1)) for a, b in combinations(P, 2) if a*b <= B]

def pair_count(Q):
    Q = set(Q)
    return sum(len(Q) - len(Q.intersection((a, b, d+1))) for a, b, d in semis)

print("odd primes, distinct odd semiprimes, admissible unequal-degree pairs:",
      len(P), len(semis), pair_count(P), flush=True)

@lru_cache(None)
def field_points(ell):
    assert ell*ell + 1 < 2**63
    return np.arange(2, ell-1, dtype=np.int64)

def witnesses(c):
    out = []
    ell = 30000
    while len(out) < 2:
        ell = int(sp.nextprime(ell))
        z = field_points(ell)
        y = np.ones_like(z)
        for k in c[1:]:
            y = (y*z + k) % ell
        for i in np.flatnonzero(y == 0):
            t = int(z[i])
            order = int(sp.n_order(t, ell))
            if order <= B:
                continue
            assert sum(k*t**j for j, k in enumerate(reversed(c))) % ell == 0
            assert pow(t, order, ell) == 1
            assert all(pow(t, order//q, ell) != 1 for q in map(int, sp.factorint(order)))
            out.append((ell, t, order))
            break
    return out

def evaluations(w, Q):
    ell, t, _ = w
    den = {p: (pow(t, p, ell)-1) % ell for p in P}
    inv = {p: pow(v, -1, ell) for p, v in den.items()}
    inv1 = pow(t-1, -1, ell)
    prime = {p: den[p]*inv1 % ell for p in Q}
    # ord(t)>B makes p -> Phi_p(t) injective throughout the search.
    assert len(set(prime.values())) == len(prime)
    opposite = [-(pow(t, a*b, ell)-1)*(t-1)*inv[a]*inv[b] % ell
                for a, b, d in semis]
    return prime, opposite

def exact_sum(p, a, b):
    d = (a-1)*(b-1)
    # Through degree d<ab, Phi_ab=(1-x)/((1-x^a)(1-x^b)).
    h = [1, -1] + [0]*(d-1)
    for k in (a, b):
        for j in range(k, d+1):
            h[j] += h[j-k]
    h += [0]*max(0, p-len(h))
    for j in range(p):
        h[j] += 1
    return sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)

assert exact_sum(7, 3, 5).as_expr() == sp.cyclotomic_poly(7, x) + sp.cyclotomic_poly(15, x)

stats = {d: Counter() for d in (4, 6)}
candidates = []
for d in stats:
    for mid in product((-1, 0, 1), repeat=d-1):
        c = (1,) + mid + (1,)
        stats[d]["enumerated"] += 1
        if c == c[::-1]:
            continue
        U = sp.Poly.from_list(c, x, domain=sp.ZZ)
        if not U.is_irreducible or U.count_roots(-sp.oo, sp.oo) != 0:
            continue
        stats[d]["eligible_U"] += 1
        if 2 % int(U.eval(-1)) == 0:
            candidates.append((c, U))

seed = (1, 0, 0, 1, 1)
candidates.sort(key=lambda item: (item[0] != seed, len(item[0]), item[0]))
assert candidates[0][0] == seed
examples = {}

for c, U in candidates:
    d = len(c)-1
    st = stats[d]
    st["passes_minus_one"] += 1
    Q = [p for p in P if (p+1) % int(U.eval(1)) == 0]
    st["U_pair_tests_after_screens"] += pair_count(Q)
    if not Q:
        continue
    w1, w2 = witnesses(c)
    A, N = evaluations(w1, Q)
    D, M = evaluations(w2, Q)
    lookup = {v: p for p, v in A.items()}
    first = both = 0
    for i, (a, b, dab) in enumerate(semis):
        p = lookup.get(N[i])
        if p is None or p in (a, b, dab+1):
            continue
        first += 1
        residue = (D[p]-M[i]) % w2[0]
        if residue:
            examples.setdefault(d, (c, (p, a, b), w1, w2, (0, residue)))
            continue
        both += 1
        S = exact_sum(p, a, b)
        R = S.rem(U)
        if not R.is_zero:
            print("Two-prime false positive:", c, (p, a, b),
                  "nonzero remainder mod 1009 (descending coefficients):",
                  [int(v) % 1009 for v in R.all_coeffs()], flush=True)
            continue
        delta = abs(p-1-dab)
        C = S.gcd(sp.Poly(x**delta-1, x, domain=sp.ZZ))
        V = S.exquo(C).exquo(U)
        assert S == C*U*V and V.degree() > 0 and V.LC() == 1 and V.TC() == 2
        st["exact_hits"] += 1
        print("COUNTEREXAMPLE (p,a,b), delta, U:", (p,a,b), delta, U.as_expr())
        print("C descending coefficients:", C.all_coeffs())
        print("V descending coefficients:", V.all_coeffs(), flush=True)
    st["one_prime_matches"] += first
    st["two_prime_matches"] += both
    if c == seed:
        print("seed witnesses (prime, root, order), matches:", w1, w2, first, both)

for d, st in stats.items():
    print("degree", d, {k: st[k] for k in
          ("enumerated", "eligible_U", "passes_minus_one", "U_pair_tests_after_screens",
           "one_prime_matches", "two_prime_matches", "exact_hits")})
    print("one-prime near miss (U descending, (p,a,b), witnesses, S residues):",
          examples.get(d))
```
