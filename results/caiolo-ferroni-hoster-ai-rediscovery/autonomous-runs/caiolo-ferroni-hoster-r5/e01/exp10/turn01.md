```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial, prod
from sympy import Poly, symbols, FallingFactorial
from sympy.functions.combinatorial.numbers import stirling

blocks = [(i, j) for i in range(1, 7) for j in range(1, 8-i)]

def types(prefix=(), start=0, budget=6):
    yield prefix
    for k in range(start, len(blocks)):
        i, j = blocks[k]
        d = i + j - 1
        if d <= budget:
            yield from types(prefix + ((i, j),), k, budget-d)

Ts = list(types())
rank = {T: sum(i+j-1 for i, j in T) for T in Ts}
support = {T: (sum(i for i, j in T), sum(j for i, j in T)) for T in Ts}
weight = {}
for T in Ts:
    I, J = support[T]
    den = prod((factorial(i)*factorial(j))**m * factorial(m)
               for (i, j), m in Counter(T).items())
    weight[T], rem = divmod(factorial(I)*factorial(J), den)
    assert rem == 0

@cache
def in_block(i, j):
    return {T: comb(i, I)*comb(j, J)*weight[T] for T, (I, J) in support.items()
            if I <= i and J <= j}

@cache
def below(T):
    out = {(): 1}
    for i, j in T:
        nxt = Counter()
        for U, n in out.items():
            for V, m in in_block(i, j).items():
                nxt[tuple(sorted(U+V))] += n*m
        out = nxt
    assert out[T] == 1
    assert sum(n for U, n in out.items() if rank[U] == 1) == sum(i*j for i, j in T)
    return out

@cache
def flags(T, mask):
    if not mask:
        return 1
    h = mask.bit_length()
    return sum(n*flags(U, mask ^ (1 << (h-1))) for U, n in below(T).items()
               if rank[U] == h)

# Flag counts in the basis binom(a,I) binom(b,J), grouped by highest flat.
F = defaultdict(lambda: [0]*64)
F[0, 0][0] = 1
for T in Ts:
    if T:
        bit = 1 << (rank[T]-1)
        for mask in range(bit):
            F[support[T]][bit | mask] += weight[T]*flags(T, mask)

# Boolean Möbius inversion gives flag h; Theorem 4.9 gives gamma.
C = {}
for IJ, f in F.items():
    h = f.copy()
    for k in range(6):
        for m in range(64):
            if m & (1 << k):
                h[m] -= h[m ^ (1 << k)]
    g = [0]*4
    for s in range(32):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[63 ^ s]
    C[IJ] = g
assert all(C[i, j] == C[j, i] for i, j in C)

@cache
def gamma(a, b):
    g = [0]*4
    for (i, j), v in C.items():
        w = comb(a, i)*comb(b, j)
        for k in range(4):
            g[k] += w*v[k]
    return tuple(g)

def H(g):
    return tuple(sum(g[k]*comb(6-2*k, p-k) for k in range(4) if k <= p <= 6-k)
                 for p in range(7))

def discr(g):
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

# Independent constant-term check: graphic characteristic polynomial = chromatic/q,
# and the signed top Möbius number after truncation is the sum of ranks 0 through 6.
q = symbols('q')
print("type counts by rank:", tuple(sum(rank[T] == r for T in Ts) for r in range(7)))
for a, b in [(3, 6), (4, 5), (5, 5), (6, 12)]:
    chrom = Poly(sum(stirling(a, k, kind=2)*FallingFactorial(q, k)*(q-k)**b
                     for k in range(1, a+1)), q)
    g = gamma(a, b)
    assert g[0] == sum(chrom.nth(a+b-k) for k in range(7))
    print("sample", (a,b), "gamma", g, "H", H(g), "disc", discr(g))

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [y-x for x, y in zip(v, v[1:])]
    return out

# A complete Newton table is a sign certificate on an unbounded integer
# quadrant: all binomial basis functions are nonnegative on integer offsets.
def certificate(a0, b0, da, db, fun):
    rows = [differences([fun(a0+i, b0+j) for j in range(db+1)]) for i in range(da+1)]
    table = {(i,j): v for j in range(db+1)
             for i, v in enumerate(differences([row[j] for row in rows]))}
    arg = min(table, key=table.get)
    return (len(table), sum(v < 0 for v in table.values()), sum(v == 0 for v in table.values()),
            arg, table[arg], table[0,0], table[da,db])

for a0, b0, strip in [(3,6,True), (4,5,False)]:
    print("Newton domain", (a0,b0), "fixed a" if strip else "quadrant",
          "(count, negatives, zeros, min index, min, origin, far corner)")
    for k in range(4):
        print("gamma", k, certificate(a0,b0,0 if strip else 6,6,
                                      lambda a,b: gamma(a,b)[k]))
    print("disc", certificate(a0,b0,0 if strip else 24,24,
                              lambda a,b: discr(gamma(a,b))))

bad = [(a,b) for a in range(3,51) for b in range(max(a,9-a),101)
       if discr(gamma(a,b)) <= 0]
print("grid nonpositive discriminants:", len(bad))
for a,b in bad[:5]:
    print("inspect", a,b,gamma(a,b),H(gamma(a,b)),discr(gamma(a,b)))
```
