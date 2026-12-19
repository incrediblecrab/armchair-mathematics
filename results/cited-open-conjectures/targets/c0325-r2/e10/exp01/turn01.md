```python
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import product, combinations
from operator import and_
from sympy import Matrix

# Bit 0 is z; bit 1+i*n+(j-1) is x_i-j*z, with i starting at zero.
def check_niceness(k, n):
    h = (1,) + (0,) * k
    pencils = [[(-j,) + tuple(int(a == i) for a in range(k))
                for j in range(1, n + 1)] for i in range(k)]
    normals = [h] + sum(pencils, [])
    dets = Counter(abs(Matrix([h, *v]).det()) for v in product(*pencils))
    blocks = [1] + [((1 << n) - 1) << (1 + i*n) for i in range(k)]
    seen, todo, ranks, defects = {()}, [()], Counter(), 0
    while todo:
        b = todo.pop()
        ranks[len(b)] += 1
        closure = 0
        for i, v in enumerate(normals):
            rows = Matrix([*b, v]).rref()[0].tolist()
            c = tuple(tuple(row) for row in rows if any(row))
            if c == b:
                closure |= 1 << i
            elif c not in seen:
                seen.add(c)
                todo.append(c)
        if b and not any((closure & block).bit_count() == 1 for block in blocks):
            defects += 1
    print("nice check (k,n), |det|:count, flats by rank, singleton defects:",
          (k, n), dict(dets), [ranks[r] for r in range(k+2)], defects)

def lattice(masks, m):
    # The first common upper bound in rank order is a join iff its entire
    # upper set equals the common upper set.
    ordered = sorted(masks, key=lambda a: (a.bit_count(), a))
    all_regions = (1 << len(ordered)) - 1
    contains = [0] * m
    for i, a in enumerate(ordered):
        bits = a
        while bits:
            b = bits & -bits
            contains[b.bit_length()-1] |= 1 << i
            bits ^= b
    ups = []
    for a in ordered:
        u = all_regions
        while a:
            b = a & -a
            u &= contains[b.bit_length()-1]
            a ^= b
        ups.append(u)
    for i, u in enumerate(ups):
        for v in ups[i+1:]:
            w = u & v
            if ups[(w & -w).bit_length()-1] != w:
                return False
    return True

def convolve(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c

def test(k, n):
    gaps = list(product(range(n+1), repeat=k))
    def sign(g):
        # Actual signs at z=1, x_i=g_i+1/2. Negation complements every bit.
        return 1 | sum(((1 << a)-1) << (1+i*n) for i, a in enumerate(g))
    positive = list(map(sign, gaps))
    m = 1 + k*n
    full = (1 << m)-1
    target = reduce(convolve, [[1, 1]] + [[1]*(n+1)]*k)
    # Independent reflections x_i -> (n+1)z-x_i and coordinate permutations.
    orbits = Counter(tuple(sorted(min(a, n-a) for a in g)) for g in gaps)
    counts, worst, variance_errors = Counter(), Fraction(0), 0
    for g, mult in orbits.items():
        b = sign(g)
        one = [s ^ b for s in positive]
        masks = one + [full ^ s for s in one]
        hist = [0]*(m+1)
        for s in masks:
            hist[s.bit_count()] += 1
        excess = Fraction(sum((hist[i]-target[i])*(2*i-m)**2
                              for i in range(m+1)), 4*len(masks))
        d = [Fraction(2*a*(n-a), n+1) for a in g]
        predicted = sum((x*y/2 for x, y in combinations(d, 2)), Fraction(0))
        variance_errors += mult * (excess != predicted)
        worst = max(worst, excess)
        p, l = hist == target, lattice(masks, m)
        counts[p, l] += mult
        if (k, n, g) == (2, 4, (2, 2)):
            up = [s for s in masks if s & 12 == 12]  # operands 4 and 8
            minimal = sorted(s for s in up if not any(t != s and t & s == t for t in up))
            print("central base (2,2): hist, target, excess, operands present,",
                  "minimal upper bounds, intersection, intersection present:",
                  hist, target, excess, {4, 8} <= set(masks),
                  minimal, reduce(and_, up), reduce(and_, up) in masks)
    print((k,n), len(gaps), counts[True,True], counts[True,False],
          counts[False,True], counts[False,False], worst, variance_errors, flush=True)

check_niceness(2, 4)
check_niceness(3, 3)
print("(k,n) positive_bases both polynomial_only lattice_only neither max_excess variance_errors")
for k, n in [(1,5), (3,1), (2,4), (2,5), (2,12), (2,20),
             (3,3), (3,5), (4,3), (5,2)]:
    test(k, n)
```
