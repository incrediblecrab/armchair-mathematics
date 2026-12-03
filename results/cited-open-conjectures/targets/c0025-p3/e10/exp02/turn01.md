```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from math import gcd, lcm, prod

N = 12
bound = F(89, 325)
U = [2**(n*(n-1)//2) * prod(2**i - (-1)**i for i in range(1, n+1))
     for n in range(N+1)]

# Exponent k denotes k/Q in Q/Z. The determinant exponent is in Z/3.
orbits = []
for d in range(1, N+1):
    Q = 2**d - (-1)**d
    seen = set()
    for k in range(Q):
        if k in seen:
            continue
        x, cycle = k, []
        while x not in seen:
            seen.add(x)
            cycle.append(x)
            x = -2*x % Q
        assert x == k
        if len(cycle) == d:
            residue = sum(cycle) % Q
            assert 3*residue % Q == 0
            orbits.append((d, Q, tuple(cycle), 3*residue//Q))
assert not any(d == 2 for d, _, _, _ in orbits)

def partitions(s, top):
    if s == 0:
        yield ()
    for i in range(min(s, top), 0, -1):
        for tail in partitions(s-i, i):
            yield (i,) + tail

@cache
def options(d, s):
    out = []
    for p in partitions(s, s):
        mult = Counter(p)
        colsq = sum(sum(i >= j for i in p)**2 for j in range(1, p[0]+1))
        exponent = colsq - sum(m*(m+1)//2 for m in mult.values())
        c = 2**(d*exponent) * prod(
            2**(d*j) - (-1)**(d*j)
            for m in mult.values() for j in range(1, m+1))
        out.append((p, c))
    return out

# Each key assigns a nonempty Jordan partition to distinct orbit IDs.
types = [{} for _ in U]
def enumerate_types(start, n, det, c, key):
    types[n][key] = (det, c)
    for i in range(start, len(orbits)):
        d, _, _, j = orbits[i]
        if n+d > N:
            break
        for s in range(1, (N-n)//d + 1):
            for p, local_c in options(d, s):
                enumerate_types(i+1, n+d*s, (det+j*s)%3,
                                c*local_c, key+((i, p),))
enumerate_types(0, 0, 0, 1, ())

def direct_sum(a, b):
    parts = dict(b)
    for i, p in a:
        parts[i] = tuple(sorted(parts.get(i, ()) + p, reverse=True))
    return tuple(sorted(parts.items()))

def projective_order(key):
    L = lcm(*(orbits[i][1] for i, p in key))
    exps = [k*(L//orbits[i][1]) for i, p in key for k in orbits[i][2]]
    odd = L // gcd(L, *(x-exps[0] for x in exps))
    maxblock = max(p[0] for i, p in key)
    return odd * 2**((maxblock-1).bit_length())

results = {}
for n in (6, 9, 5, 7, 8, 10, 11, 12):
    su = U[n]//3
    center = gcd(3, n)
    degree = U[n]//(U[2]*U[n-2])

    # Count stabilizer elements by ambient U_n class, using the ordered
    # decomposition W + W^perp. Only determinant-one products are needed.
    hits = Counter()
    for a, (ja, ca) in types[2].items():
        for b, (jb, cb) in types[n-2].items():
            if (ja+jb)%3 == 0:
                hits[direct_sum(a, b)] += (U[2]//ca)*(U[n-2]//cb)
    assert sum(hits.values()) == U[2]*U[n-2]//3

    masses = Counter()
    byshape = defaultdict(lambda: [0, 0])
    byorder = Counter()
    D = fixed_sum = missed = 0
    for key, (det, c) in types[n].items():
        size, rem = divmod(U[n], c)
        assert not rem
        masses[det] += size
        if det:
            continue
        fixed, rem = divmod(degree*hits.get(key, 0), size)
        assert not rem
        fixed_sum += size*fixed

        linear_parts = [r for i, p in key if orbits[i][0] == 1 for r in p]
        assert bool(fixed) == (2 in linear_parts or linear_parts.count(1) >= 2)
        if fixed == 0:
            D += size
            missed += 1
            if n in (6, 9):
                shape = tuple(sorted((orbits[i][0], p) for i, p in key))
                byshape[shape][0] += 1
                byshape[shape][1] += size
            if n == 6:
                byorder[projective_order(key)] += size
        elif n == 6:
            assert projective_order(key) != 11

    assert [masses[j] for j in range(3)] == [su]*3
    assert fixed_sum == su and D % center == 0
    delta = results[n] = F(D, su)
    print(f"n={n} degree={degree} PSU_derangements={D//center} "
          f"PSU_order={su//center} delta={delta} gap={delta-bound} "
          f"missed_determinant_one_U_classes={missed}")
    if n in (6, 9):
        print("  shape = ((orbit length, Jordan partition), ...); "
              "multiplicity counts labeled U-classes; weight is relative to SU")
        for shape, (mult, mass) in sorted(byshape.items()):
            print(" ", shape, mult, str(F(mass, su)))
    if n == 6:
        assert F(byorder[11], su) == F(2, 11)
        print("  projective order : exact derangement weight",
              {o: str(F(m, su)) for o, m in sorted(byorder.items())})
        print("  residual after order 11:", F(D-byorder[11], su),
              "versus cutoff", bound-F(2, 11))

nmin = min(results, key=results.get)
print("Minimum:", nmin, results[nmin], "gap:", results[nmin]-bound)
print("Violating dimensions:", [n for n in sorted(results) if results[n] < bound])
```
