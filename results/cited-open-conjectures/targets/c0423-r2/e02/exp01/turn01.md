```python
from collections import Counter
from itertools import permutations, product
from math import isqrt, prod
from sympy import Matrix, factorint, primerange

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def line(v, p):
    s = pow(next(x % p for x in v if x % p), -1, p)
    return tuple(x*s % p for x in v)

V = list(product(range(5), repeat=3))
lines = {line(v, 5) for v in V if any(v)}
good = {a for a in lines if dot(a, a) % 5 in (1, 4)}

def orbit(v):
    return {line(tuple(x*s for x, s in zip(w, signs)), 5)
            for w in permutations(v) for signs in product((-1, 1), repeat=3)}

F, G = orbit((0, 0, 1)), orbit((1, 1, 2))
assert F.isdisjoint(G) and F | G == good
print("projective lines, isotropic, square-norm orbit sizes:",
      len(lines), sum(dot(a, a) % 5 == 0 for a in lines), len(F), len(G))
for r in (2, 3):
    h = Counter((sum(dot(a, v) % 5 == 0 for a in F),
                 sum(dot(a, v) % 5 == 0 for a in G))
                for v in V if dot(v, v) % 5 == r)
    print("norm residue, histogram (perpendicular F,G lines):", r, dict(sorted(h.items())))
B = Matrix([[-1,-1,0], [1,-1,1], [0,1,2]])
print("G basis determinant and Gram:", B.det(), (B.T*B).tolist())

# A nonintegral norm-one neighbor vector is a/p, with a in the
# source lattice, |a|^2=p^2, and a nonzero mod p. Its neighbor
# is determined uniquely by the isotropic projective line of a.
def neighbors(p):
    roots = {}
    for j in range(p):
        roots.setdefault(j*j % p, []).append(j)
    iso = [(1,i,j) for i in range(p) for j in roots.get((-1-i*i) % p, ())]
    iso += [(0,1,j) for j in roots.get(p-1, ())]
    assert len(iso) == p+1
    # Integral norm-one vectors already in the source survive exactly
    # for perpendicular lines. L has +/-e1,+/-e2; M has none.
    hits = [{a: 2*((a[0] == 0) + (a[1] == 0)) for a in iso},
            dict.fromkeys(iso, 0)]
    counts = [0, 0]
    sq = {j*j:j for j in range(p+1)}
    signed = [(0,)] + [(-j,j) for j in range(1,p+1)]
    for x in range(p+1):
        rem = p*p-x*x
        for y in range(isqrt(rem)+1):
            z = sq.get(rem-y*y)
            if z is None:
                continue
            for v in product(signed[x], signed[y], signed[z]):
                i, j, k = v
                inside = (k % 5 == 0, (i+j+2*k) % 5 == 0)
                for s in (0, 1):
                    if inside[s]:
                        counts[s] += 1
                        if any(h % p for h in v):
                            hits[s][line(v, p)] += 1
    assert all(c in (0, 4) for d in hits for c in d.values())
    A = tuple((sum(c == 4 for c in d.values()), sum(c == 0 for c in d.values()))
              for d in hits)
    lam = A[0][0]-A[1][0]
    chi = 1 if p % 4 == 1 else -1
    assert 4*lam == counts[0]-counts[1]+4*chi
    assert A[0][1] == 4*A[1][0] and 5*A[1][0] == p+1-lam
    return A, lam

primes = [int(p) for p in primerange(3,252) if p != 5] + [1009]
results = {p: neighbors(p) for p in primes}
for p in (3,7,11,13,17,19,251,1009):
    print("p, neighbor matrix (L,M), nonconstant eigenvalue:", p, *results[p])
print("number of primes, missing cross-edges, violations of lambda^2<=4p:",
      len(primes), [p for p,(A,l) in results.items() if not A[0][1]],
      [p for p,(A,l) in results.items() if l*l > 4*p])

# Test the transfer from the actual miss m=22 beyond the prior search limit.
p = 1009
t = 22*p*p
n = (t-2)//20
assert t == 20*n+2
def r2(k):
    fac = factorint(k)
    if any(q % 4 == 3 and e % 2 for q,e in fac.items()):
        return 0
    return 4*prod(e+1 for q,e in fac.items() if q % 4 == 1)

rf = 0
first = None
for w in range(isqrt(t)//5+1):
    rem = t-25*w*w
    c = r2(rem)
    rf += (1 if w == 0 else 2)*c
    if c and first is None:
        for u in range(1,isqrt(rem)+1,2):
            v = isqrt(rem-u*u)
            if v*v != rem-u*u:
                continue
            u = u if u % 5 == 1 else -u
            v = v if v % 5 == 1 else -v
            x,y,z = (u-1)//10,(v+5*w-1)//10,(v-5*w-1)//10
            assert x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2 == n
            first = (u,v,w), (x,y,z)
            break
        assert first is not None

small = [v for v in product(range(-4,5), repeat=3) if dot(v,v) == 22]
rf22 = sum(k % 5 == 0 for i,j,k in small)
rg22 = sum((i+j+2*k) % 5 == 0 for i,j,k in small)
assert rf22 == 0 and rf == results[p][0][0][1]*rg22
print("control r_L(22), r_M(22):", rf22, rg22)
print("t, n, exact r_L(t), first (u,v,w) and (x,y,z):", t, n, rf, first)
```
