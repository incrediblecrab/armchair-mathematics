```python
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, factorial
import sympy as s

# Each column is the three-bit left neighborhood of a right vertex.
# A flat has pairwise disjoint distinct nonempty neighborhoods.
flats = []
multiplicity = Counter()
representative = {}
for cols in product(range(8), repeat=6):
    blocks = Counter(c for c in cols if c)
    if not blocks or any(a & b for a, b in combinations(blocks, 2)):
        continue
    typ = tuple(sorted((c.bit_count(), count) for c, count in blocks.items()))
    if sum(a + b - 1 for a, b in typ) > 6:
        continue
    edges = sum(c << (3*j) for j, c in enumerate(cols))
    flats.append((edges, typ))
    multiplicity[typ] += 1
    representative.setdefault(typ, edges)

rank = lambda typ: sum(a + b - 1 for a, b in typ)
chains = {}
C = [[0]*7 for _ in range(64)]
C[0][0] = 1
for typ in sorted(representative, key=rank):
    F = representative[typ]
    bit = 1 << (rank(typ) - 1)
    below = Counter(u for E, u in flats if E != F and (E & F) == E)
    ways = Counter({bit: 1})
    for u, count in below.items():
        for T, v in chains[u].items():
            ways[T | bit] += count*v
    chains[typ] = ways
    b = sum(j for _, j in typ)
    copies, rem = divmod(multiplicity[typ], comb(6, b))
    assert rem == 0
    for T, v in ways.items():
        C[T][b] += copies*v

# Flag h-vector by subset Mobius inversion, then Theorem 4.9.
B = [row[:] for row in C]
for i in range(6):
    for T in range(64):
        if T & (1 << i):
            B[T] = [v-w for v, w in zip(B[T], B[T ^ (1 << i)])]
A = [[0]*7 for _ in range(4)]
for S in range(32):
    if not (S & (S << 1)):
        j = S.bit_count()
        A[j] = [v+w for v, w in zip(A[j], B[63 ^ S])]
print("gamma rows in binom(n,b), columns b=0,...,6:", *A, sep="\n")

k = s.symbols('k')  # n = 6+k
basis = [s.prod(k+6-i for i in range(b))/factorial(b) for b in range(7)]
g = [s.Poly(sum(v*w for v,w in zip(row,basis)), k, domain=s.QQ) for row in A]
d,c,b,a = g
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
print("G_6 ascending:", [p.eval(0) for p in g])
print("gamma shifted coefficient minima:", [min(p.all_coeffs()) for p in g])
print("D degree, D(6), leading coefficient:", D.degree(), D.eval(0), D.LC())
print("D(6+k) coefficient signs, descending:", [int(s.sign(v)) for v in D.all_coeffs()])
print("D real root isolators in k>=0:", D.intervals(inf=0, eps=s.Rational(1,1000)))

# Look for a short sign certificate that also separates the cubic roots uniformly.
for t in map(s.Rational, ["-10","-4","-2","-1","-1/2","-1/3","-1/4","-1/8","-1/16","-1/32","0"]):
    p = sum((g[j]*t**j for j in range(4)), s.Poly(0,k,domain=s.QQ))
    signs = set(map(s.sign,p.all_coeffs()))
    if len(signs) == 1:
        print("uniform sign G_(6+k)(%s):" % t, signs.pop())
```
