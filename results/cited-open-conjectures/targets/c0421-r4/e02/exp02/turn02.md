```python
from math import prod
from collections import Counter
import sympy as s

x = s.symbols("x")
J = [(5, 6, 7), (6, 7, 8), (7, 8, 9)]
Q = {}
for r in range(5, 10):
    P = s.Poly(s.legendre(r, x), x)
    Q[r] = s.Poly.from_list([P.nth(i) for i in range(r, -1, -2)], x
                            ).clear_denoms(convert=True)[1].primitive()[1]

def sc(a):
    assert a > 0
    return prod(int(l) for l, e in s.factorint(a).items() if e % 2)

D = {r: sc(f.discriminant()) for r, f in Q.items()}
N = {r: sc((-1)**f.degree() * f.TC() * f.LC()) for r, f in Q.items()}
assert D[7]*D[8] == 4*N[7]
print("squareclass obstruction D7*D8=4*N7:", D[7], D[8], N[7])

# For the latter two windows full flipping is impossible. At deficit one
# every Q still splits (d-1 rational roots force the last to be rational).
# Consequently chi(N7)=+1 and the sole square root-value must be in Q7.
target = {A: {r: Q[r].degree() - int(8 in A and r == 7) for r in A} for A in J}
bad = {}
for A in J:
    H = s.Poly(prod(Q[r].as_expr().subs(x, x*x) for r in A), x).sqf_part()
    assert H.degree() == 2*sum(Q[r].degree() for r in A)
    bad[A] = set(map(int, s.factorint(abs(2*H.LC()*H.discriminant()))))
    print("window, excluded primes, target per rank:", A, sorted(bad[A]), target[A])

# Sieve exactly the necessary quadratic Frobenius characters by reciprocity.
ells = sorted({int(l) for a in list(D.values())+list(N.values())
               for l in s.factorint(a)})
def mask(a):
    return sum(1 << i for i, l in enumerate(ells) if a % l == 0)
allowed = {}
for sig in range(1 << len(ells)):
    allowed[sig] = [A for A in J if all(
        (sig & mask(D[r])).bit_count() % 2 == 0 and
        (sig & mask(N[r])).bit_count() % 2 == target[A][r] % 2 for r in A)]
qrbits = {}
for i, l in enumerate(ells):
    if l == 2:
        qrbits[l] = tuple((1 << i) if n in (3, 5) else 0 for n in range(8))
    else:
        qrbits[l] = tuple((1 << i) if pow(n, (l-1)//2, l) == l-1 else 0
                          for n in range(l))
recip = sum(1 << i for i, l in enumerate(ells) if l % 4 == 3)
coeff = {r: list(map(int, reversed(f.all_coeffs()))) for r, f in Q.items()}

def remainder(r, p):
    # X^m mod Q_r, left-to-right squaring and multiplication by X.
    f = coeff[r]
    d = len(f)-1
    u = -pow(f[-1], -1, p)
    red = [(u*a) % p for a in f[:-1]]
    v = [0, 1] + [0]*(d-2)
    for bit in bin((p-1)//2)[3:]:
        t = [0]*(2*d-1)
        for i, a in enumerate(v):
            t[2*i] += a*a
            for k in range(i):
                t[i+k] += 2*a*v[k]
        for k in range(2*d-2, d-1, -1):
            a = t[k] % p
            for i, b in enumerate(red):
                t[k-d+i] += a*b
        v = [a % p for a in t[:d]]
        if bit == "1":
            a = v[-1]
            v = [(z+a*b) % p for z, b in zip([0]+v[:-1], red)]
    return v

def survivor(p):
    m = (p-1)//2
    for c in range(2, p):
        if pow(c, m, p) != p-1:
            continue
        a = b = w = fac = den = 1
        for r in range(2, m+1):
            a, b = b, ((2*r-1)*(1 if r % 2 else c)*b - (r-1)**2*a) % p
            if not b:
                break
            w = w*b % p
            fac = fac*r % p
            den = den*fac % p
        else:
            return c, w*pow(den, -1, p) % p

limit = 25_000_000
found, tested = {}, Counter()
for lo in range(3, limit+1, 200_000):
    for p in s.sieve.primerange(lo, min(lo+200_000, limit+1)):
        p = int(p)
        if p < 15:
            continue
        sig = recip if p % 4 == 3 else 0
        for l in ells:
            sig ^= qrbits[l][p % (8 if l == 2 else l)]
        vac = {}
        for A in allowed[sig]:
            if A in found or p in bad[A] or 2*max(A)+1 > p:
                continue
            assert not any(D[r] % p == 0 or N[r] % p == 0 for r in A)
            tested[A] += 1
            for r in sorted(A, key=lambda r: (target[A][r] < Q[r].degree(), -r)):
                if r not in vac:
                    vac[r] = remainder(r, p)
                v = vac[r]
                if target[A][r] == Q[r].degree():
                    if v != [p-1]+[0]*(len(v)-1):
                        break
                else:
                    g = s.Poly.from_list(list(reversed([v[0]+1]+v[1:])), x, modulus=p)
                    if g.gcd(Q[r].set_modulus(p)).degree() != target[A][r]:
                        break
            else:
                roots = {}
                for r in A:
                    facs = s.factor_list(Q[r].set_modulus(p))[1]
                    assert all(f.degree() == e == 1 for f, e in facs)
                    vals = sorted(-int(f.TC())*pow(int(f.LC()), -1, p) % p
                                  for f, _ in facs)
                    roots[r] = [v for v in vals if pow(v, (p-1)//2, p) == p-1]
                    assert len(roots[r]) == target[A][r]
                T = sum(target[A].values())
                assert len(set().union(*roots.values())) == T
                found[A] = p
                print("window, least maximizing good p, T/m, roots, all-rank (c,W):",
                      A, p, (T, (p-1)//2), roots, survivor(p), flush=True)
        if len(found) == len(J):
            break
    if len(found) == len(J):
        break
print("unattained targets through", limit, [A for A in J if A not in found])
print("character-admissible candidates tested through first attainment or cutoff:", dict(tested))
```
