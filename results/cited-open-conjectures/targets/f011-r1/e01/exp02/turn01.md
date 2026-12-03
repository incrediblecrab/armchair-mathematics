```python
from collections import Counter
from math import comb, factorial, gcd, lcm, prod
from sympy import Poly, ZZ, factor, symbols

t = symbols("t")

def partitions(n, least=1):
    if n == 0:
        yield ()
    for j in range(least, n + 1):
        for rest in partitions(n - j, j):
            yield (j,) + rest

def poly(coeffs):
    return Poly.from_list(coeffs[::-1], t, domain=ZZ)

def class_data(n, k, q, lam):
    r, L = len(lam), lcm(*lam)
    cutoff = r * L
    top = cutoff + L - 1  # one extra period to cross-check the reconstruction
    D = [1]
    fixed_subsets = [1]
    U = [1] + [0] * (k * top)
    for j in lam:
        D = [x - y for x, y in zip(D + [0]*j, [0]*j + D)]
        fixed_subsets = [x + y for x, y in
                         zip(fixed_subsets + [0]*j, [0]*j + fixed_subsets)]
        for s in range(j, len(U)):
            U[s] += U[s-j]

    # U[s] = [z^s] 1/D(z). For upper bound b <= h-1,
    # the bounded generating polynomial is D(z^h)/D(z).
    terms = [(s, c) for s, c in enumerate(D) if c]
    F = [1]
    for m in range(1, top + 1):
        value = 0
        for a in range(q):
            target = m*k - (n//q)*a
            h = m + (a == 0)
            for s, c in terms:
                u = target - h*s
                if u < 0:
                    break
                value += c * U[u]
        F.append(value)
    assert F[1] == fixed_subsets[k] + 1  # fixed vertices plus the barycenter

    B = [(-1)**j * comb(r, j) for j in range(r + 1)]
    N = [sum(B[j]*F[m-j*L] for j in range(min(r, m//L) + 1))
         for m in range(top + 1)]
    assert not any(N[cutoff:])
    den = Poly(1 - t**L, t, domain=ZZ)**r
    num = poly(N[:cutoff]) * poly(D)
    Q, R = num.div(den)

    coeff = tuple(sum(c*F[i-s] for s, c in terms if s <= i)
                  for i in range(n))
    if R.is_zero:
        assert Q.degree() < n and coeff == tuple(Q.nth(i) for i in range(n))
        return coeff, None
    reduced_den = den.exquo(den.gcd(num)).monic()
    return coeff, str(factor(reduced_den.as_expr()))

tested = polynomial = hits = 0
for n in range(5, 11):
    order = factorial(n)
    sizes = {lam: order // prod(j**v * factorial(v)
                                 for j, v in Counter(lam).items())
             for lam in partitions(n)}
    assert sum(sizes.values()) == order
    for k in range(2, n//2 + 1):
        for q in range(1, n + 1):
            if n % q or q % (n // gcd(n, k)):
                continue
            tested += 1
            classes, poles = {}, []
            for lam in sizes:
                classes[lam], pole = class_data(n, k, q, lam)
                if pole is not None:
                    poles.append((lam, pole))

            H = classes[(1,)*n]
            assert H[1] == comb(n, k) + 1 - n and H[-1] == 1 and min(H) > 0
            sums = [sum(sizes[lam]*v[i] for lam, v in classes.items())
                    for i in range(n)]
            assert all(x % order == 0 for x in sums)
            mult = tuple(x // order for x in sums)
            assert mult[:2] == (1, 1)
            label = f"(n,k,q)={n,k,q}"
            if poles:
                print(label, "NONPOLY; pole classes:", len(poles),
                      "first (type, reduced denominator):", poles[0],
                      "formal multiplicities through degree n-1:", mult)
                continue

            polynomial += 1
            print(label, "POLY; trivial multiplicities:", mult)
            zeros = [i for i in range(n) if mult[i] == 0]
            if zeros:
                hits += 1
                print("HIT", label, "degrees:", zeros, "h*:", H,
                      "weighted sums at hits:", [sums[i] for i in zeros])
                for lam, v in classes.items():
                    print("  type:", lam, "class size:", sizes[lam],
                          "quotient coefficients:", v)
print("TOTAL parameter triples:", tested, "polynomial:", polynomial,
      "nonpolynomial:", tested - polynomial, "counterexamples:", hits)
```
