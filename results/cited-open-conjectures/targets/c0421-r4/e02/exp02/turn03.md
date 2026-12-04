```python
from itertools import product
from math import lcm, prod
import warnings
import sympy as s
from sympy.utilities.exceptions import SymPyDeprecationWarning

warnings.simplefilter("ignore", category=SymPyDeprecationWarning)
x = s.symbols("x")
ranks = range(4, 25)
windows = [tuple(range(j, j+3)) for j in range(4, 23)]
Q, d, N, D = {}, {}, {}, {}

def squareclass(a):
    assert a > 0
    return prod(int(l) for l, e in s.factorint(a).items() if e % 2)

for r in ranks:
    P = s.Poly(s.legendre(r, x), x)
    Q[r] = s.Poly.from_list([P.nth(i) for i in range(r, -1, -2)], x
                            ).clear_denoms(convert=True)[1].primitive()[1]
    d[r] = Q[r].degree()
    N[r] = squareclass((-1)**d[r] * Q[r].TC() * Q[r].LC())
    D[r] = squareclass(Q[r].discriminant())

for J in windows:
    H = s.Poly(prod(Q[r].as_expr().subs(x, x*x) for r in J), x)
    assert H.TC() and H.gcd(H.diff()).degree() == 0

def signatures(J):
    # All joint characters of the discriminants and root products.
    a = [D[r] for r in J] + [N[r] for r in J]
    V = {0}
    for l in set().union(*(set(s.factorint(n)) for n in a)):
        col = sum((1 << i) for i, n in enumerate(a) if n % l == 0)
        V |= {z ^ col for z in V}
    return V

def optimum(J):
    scores = []
    for z in signatures(J):
        ds = tuple((z >> i) & 1 for i in range(3))
        ns = tuple((z >> (3+i)) & 1 for i in range(3))
        # Odd base permutation moves >=2 pairs; for even permutation
        # identity is optimal, subject to the parity of the sign vector.
        h = tuple(d[r]-2 if b else d[r]-int(d[r] % 2 != n)
                  for r, b, n in zip(J, ds, ns))
        scores.append((sum(h), ds, ns, h))
    top = max(t[0] for t in scores)
    return top, [t[1:] for t in scores if t[0] == top]

# Certificates for the projected group on the y=x^2 roots, and the
# subgroup fixing all y. All witness primes exceed twice the largest rank.
trans, two = {}, {r: 0 for r in ranks if d[r] == 2}
pure, mixed = {}, {}
raw = {}
for p in map(int, s.primerange(53, 4000)):
    active = {r for J in windows for r in J
              if not all(t in trans and t in two and (J,t) in pure and (J,t) in mixed
                         for t in J)}
    if not active:
        break
    types = {}
    for r in active:
        f = Q[r].set_modulus(p)
        assert f.degree() == d[r] and f.TC()
        fs = f.factor_list()[1]
        assert all(e == 1 for g, e in fs)
        cycles = []
        for g, _ in fs:
            k = g.degree()
            norm = (-1)**k * int(g.TC()) * pow(int(g.LC()), -1, p) % p
            sign = int(pow(norm, (p-1)//2, p) == p-1)
            cycles.append((k, sign))
        cycles.sort()
        types[r] = cycles
        if len(cycles) == 1:
            trans.setdefault(r, p)
        if any(k == d[r]-1 for k, _ in cycles):
            two.setdefault(r, p)
    for J in windows:
        if not all(r in types for r in J):
            continue
        evens = [(r, k) for r in J for k, _ in types[r] if k % 2 == 0]
        if len(evens) == 1 and evens[0][1] == 2:
            # An odd power gives a transposition supported on this block alone.
            pure.setdefault((J, evens[0][0]), p)
        e = lcm(*(k for r in J for k, _ in types[r]))
        for r in J:
            # Frob^e fixes every y. On a k-cycle the common flip bit is
            # chi encoded as 0/1, multiplied by e/k modulo 2.
            bits = {b*((e//k) % 2) for k, b in types[r]}
            if len(bits) == 2:
                mixed.setdefault((J, r), p)
        if J == (7,8,9):
            raw[p] = tuple(types[r] for r in J)

for J in windows:
    missing = [(r, name) for r in J for name, ok in (
        ("transitive", r in trans), ("2-transitive", r in two),
        ("pure-swap", (J,r) in pure), ("mixed-sign", (J,r) in mixed)) if not ok]
    # Transitivity and a (d-1)-cycle imply 2-transitivity. Conjugate each
    # pure swap to get every pure swap, so the base group is the product
    # of symmetric groups. Commuting a mixed sign vector with a lift of a
    # pure swap yields a pure vector of weight 2. Hence the sign kernel
    # contains every block's even-weight subspace.
    #
    # Given an attainable multiquadratic signature, [G,G] preserves it
    # and projects onto the product of alternating groups. Thus any base
    # permutations of the specified parities can be chosen; the even-weight
    # sign subspaces then realize any sign placement of the specified parities.
    T, patterns = optimum(J)
    print("J, capacity, T bound, exact?, #optimal signatures, example (disc,norm,h):",
          J, sum(d[r] for r in J), T, not missing, len(patterns), patterns[0],
          ("missing", missing) if missing else "")
    if J == (7,8,9) and not missing:
        cert = [(r, trans[r], two[r], pure[J,r], mixed[J,r]) for r in J]
        print("r, transitive, (d-1)-cycle, pure swap, mixed sign primes:", cert)
        for p in sorted({p for row in cert for p in row[1:]}):
            print("certificate p, signed factor degrees for Q7,Q8,Q9:", p, raw[p])
```
