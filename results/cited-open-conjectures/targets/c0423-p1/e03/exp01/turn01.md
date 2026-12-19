```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt
from sympy import primerange

def norm(v):
    return sum(x*x for x in v)

def sandwich(q, v):
    a, b, c, d = q
    x, y, z = v
    h = a*a - b*b - c*c - d*d
    k = 2*(b*x + c*y + d*z)
    return (h*x + k*b + 2*a*(c*z-d*y),
            h*y + k*c + 2*a*(d*x-b*z),
            h*z + k*d + 2*a*(b*y-c*x))

def rot5(q, v):
    inv = pow(norm(q), -1, 5)
    return tuple(x*inv % 5 for x in sandwich(q, v))

def projective(q):
    inv = pow(next(x for x in q if x % 5), -1, 5)
    return tuple(x*inv % 5 for x in q)

def twice_hurwitz(p):
    # Q = 2q: its four entries have the same parity and norm 4p.
    limit = isqrt(4*p)
    for parity in (0, 1):
        coords = [x for x in range(-limit, limit+1) if x % 2 == parity]
        pairs = defaultdict(list)
        for a, b in product(coords, repeat=2):
            s = a*a + b*b
            if s <= 4*p:
                pairs[s].append((a, b))
        for s, left in pairs.items():
            for ab, cd in product(left, pairs.get(4*p-s, ())):
                yield ab + cd

e = (1, 1, 1)
F = range(5)
sphere = {v for v in product(F, repeat=3) if norm(v) % 5 == 3}
bad = {v for v in sphere if 0 not in v}
assert bad == set(product((1, 4), repeat=3))
norm_one = [q for q in product(F, repeat=4) if norm(q) % 5 == 1]
images = Counter(rot5(q, e) for q in norm_one)
print("norm-one elements; orbit size; fiber sizes; elements hitting zero:",
      len(norm_one), len(images), sorted(set(images.values())),
      sum(n for v, n in images.items() if 0 in v))
q0 = (1, 1, 0, 2)
print("finite-group certificate (q, N(q) mod 5, image):", q0, norm(q0) % 5, rot5(q0, e))

keys = sorted({projective(q) for q in product(F, repeat=4) if norm(q) % 5})
hit_keys = [q for q in keys if 0 in rot5(q, e)]
print("Successful residue mask: bit j indexes the j-th lexicographic projective")
print("quaternion (first nonzero entry 1) with invertible norm and 0 in rot5(q,e).")
print("p | successful q / 24 | distinct successful / distinct moves | mask (hex)")
fractions = {}
example = None
for p in map(int, primerange(3, 200)):
    if p == 5:
        continue
    Qs = list(twice_hurwitz(p))
    assert len(Qs) == 24*(p+1)
    mult = Counter(map(projective, Qs))
    hits = {q for q in mult if 0 in rot5(q, e)}
    count = sum(mult[q] for q in hits)
    assert count % 24 == 0
    assert all(sum(m for q, m in mult.items() if 0 in rot5(q, v)) == count for v in bad)
    fractions[p] = Fraction(count, len(Qs))
    mask = sum(1 << j for j, q in enumerate(hit_keys) if q in hits)
    print(f"{p:3} {count//24:4} {len(hits):2}/{len(mult):2} {mask:x}")

    if p == 11:
        # The quotient 22 has only permutations/signs of (2,3,3).
        b = (2, 3, 3)
        for Q in sorted(Qs, key=lambda Q: (any(x % 2 for x in Q),
                                           sum(x < 0 for x in Q), Q)):
            raw = sandwich(Q, b)
            assert all(x % 4 == 0 for x in raw)
            v = tuple(x//4 for x in raw)
            assert norm(v) == p*p*22
            if all(x % 5 for x in v):
                continue
            j = next(i for i, x in enumerate(v) if x % 5 == 0)
            w = v[j]//5
            u, h = [x for i, x in enumerate(v) if i != j]
            if u % 2 == 0:
                u, h = h, u
            u = u if u % 5 == 1 else -u
            h = h if h % 5 == 1 else -h
            numer = (u-1, h+5*w-1, h-5*w-1)
            assert all(x % 10 == 0 for x in numer)
            x, y, z = (a//10 for a in numer)
            n = x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2
            assert 20*n+2 == p*p*22 == u*u+h*h+25*w*w
            example = (Q, b, v, (u,h,w), (x,y,z), n)
            break

print("primes tested:", len(fractions))
for label, f in (("minimum", min(fractions.values())), ("maximum", max(fractions.values()))):
    print(label, "successful fraction:", f, "at", [p for p in fractions if fractions[p] == f])
print("example (2q, b, q*b*qbar, (u,v,w), (x,y,z), n):", example)
```
