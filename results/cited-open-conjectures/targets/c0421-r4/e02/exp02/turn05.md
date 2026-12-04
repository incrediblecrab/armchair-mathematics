```python
from fractions import Fraction
from itertools import product
from math import comb, factorial, lcm, prod
import sympy as s

x = s.symbols("x")
windows = [tuple(range(j, j+3)) for j in range(2, 11)]
ranks = range(2, 13)
Q, coeff, D, N = {}, {}, {}, {}

def sc(a):
    assert a > 0
    return prod(int(l) for l, e in s.factorint(a).items() if e % 2)

for r in ranks:
    coeff[r] = [(-1)**k * comb(r, k) * comb(2*r-2*k, r)
                for k in range(r//2+1)]
    f = s.Poly.from_list(coeff[r], x).primitive()[1]
    Q[r] = f
    D[r] = sc(f.discriminant())
    N[r] = sc((-1)**f.degree() * f.TC() * f.LC())

# Verify that the signed-permutation group is the full inverse image of
# its multiquadratic signatures, including the windows with linear Q_r.
bad, pure, mixed, trans, two = {}, {}, {}, {}, {}
for J in windows:
    H = s.Poly(prod(Q[r].as_expr().subs(x, x*x) for r in J), x)
    assert H.gcd(H.diff()).degree() == 0
    bad[J] = set(s.factorint(abs(2*H.LC()*H.discriminant())))

def certified(J):
    return all(r//2 == 1 or (r in trans and (r//2 == 2 or r in two)
                             and (J,r) in pure and (J,r) in mixed) for r in J)

for p in map(int, s.primerange(29, 4000)):
    todo = [J for J in windows if not certified(J) and p not in bad[J]]
    if not todo:
        if all(map(certified, windows)):
            break
        continue
    cycles = {}
    for r in set().union(*todo):
        f = Q[r].set_modulus(p)
        fs = f.factor_list()[1]
        assert all(e == 1 for _, e in fs) and f.degree() == r//2
        cycles[r] = []
        for g, _ in fs:
            k = g.degree()
            norm = (-1)**k * int(g.TC()) * pow(int(g.LC()), -1, p) % p
            cycles[r].append((k, int(pow(norm, (p-1)//2, p) == p-1)))
        if len(cycles[r]) == 1:
            trans.setdefault(r, p)
        if any(k == r//2-1 for k, b in cycles[r]):
            two.setdefault(r, p)
    for J in todo:
        evens = [(r,k) for r in J for k,b in cycles[r] if k % 2 == 0]
        if len(evens) == 1 and evens[0][1] == 2:
            pure.setdefault((J, evens[0][0]), p)
        e = lcm(*(k for r in J for k,b in cycles[r]))
        for r in J:
            if len({(b*(e//k)) % 2 for k,b in cycles[r]}) == 2:
                mixed.setdefault((J,r), p)
assert all(map(certified, windows))

def signatures(J):
    a = [D[r] for r in J] + [N[r] for r in J]
    V = {0}
    for l in set().union(*(set(s.factorint(n)) for n in a)):
        col = sum(1 << i for i,n in enumerate(a) if n % l == 0)
        V |= {z ^ col for z in V}
    return V

def counts(d, disc, norm):
    # Number of signed permutations at each T within one parity signature.
    out = [0]*(d+1)
    for f in range(d+1):
        t = d-f
        der = sum((-1)**i * (factorial(t)//factorial(i)) for i in range(t+1))
        imbalance = 1 if t == 0 else (-1)**(t-1)*(t-1)
        permutations = comb(d,f) * ((der + (-1)**disc*imbalance)//2)
        for h in range(f+1):
            signs = comb(f,h) * (2**(t-1) if t else int(h % 2 == norm))
            out[h] += permutations*signs
    return out

first = {2:211, 3:461, 4:3049, 5:411503, 6:2868617, 7:45925151}
for J in windows:
    V = signatures(J)
    dist = [0]*(1+sum(r//2 for r in J))
    for z in V:
        factors = [counts(r//2, (z >> i)&1, (z >> (3+i))&1) for i,r in enumerate(J)]
        for hs in product(*(range(len(a)) for a in factors)):
            dist[sum(hs)] += prod(a[h] for a,h in zip(factors,hs))
    order = sum(dist)
    ambient = prod(2**(r//2)*factorial(r//2) for r in J)
    assert order * 2**sum(1 + int(r//2 >= 2) for r in J) == ambient*len(V)
    T = max(h for h,n in enumerate(dist) if n)
    mean = Fraction(sum(h*n for h,n in enumerate(dist)), order)
    print("J, |G|, maximum, maximizing elements, density, mean T, least good p:",
          J, order, T, dist[T], Fraction(dist[T],order), mean, first.get(J[0]), flush=True)

# Finish the all-ranks test for the last explicit maximizing prime.
p = first[7]
assert s.isprime(p)
m = (p-1)//2
def certify(c):
    a = b = fac = numerator = denominator = 1
    for r in range(2,m+1):
        a,b = b, ((2*r-1)*(1 if r % 2 else c)*b - (r-1)**2*a) % p
        if not b:
            return r, 0
        fac = fac*r % p
        numerator = numerator*b % p
        denominator = denominator*fac % p
        if r in coeff:
            direct = 0
            for v in coeff[r]:
                direct = (direct*c+v) % p
            assert b*2**r % p == direct*fac % p
    assert fac*fac % p == pow(-1,m+1,p)
    return None, numerator*pow(denominator,-1,p) % p

for c in range(2,p):
    if pow(c,m,p) != p-1:
        continue
    zero,W = certify(c)
    if zero is None:
        print("all-rank survivor: (p,m,c,c^m mod p,product Q_r(c) mod p)",
              (p,m,c,pow(c,m,p),W), flush=True)
        break
    print("rejected nonresidue and first vanishing rank:", c,zero,flush=True)
else:
    raise AssertionError("all nonresidues covered; reconstruct the full zero-rank table")
```
