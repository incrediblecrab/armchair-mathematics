```python
from itertools import product
from math import comb, lcm, prod

ALL = 63

def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b

def components(s):
    parts = [{i} for i in range(6)]
    for b in bits(s):
        i = b.bit_length() - 1
        a = next(p for p in parts if i in p)
        c = next(p for p in parts if (i + 1) % 6 in p)
        if a is not c:
            a.update(c)
            parts.remove(c)
    return [sum(1 << i for i in p) for p in parts]

COMP = [components(s) for s in range(64)]

def flags(coords, thin=0):
    # Bits 0:6 mark occupied sides; bits 6:12 mark doubled/full
    # sides; bits 12:18 mark coordinate columns. Thin sides have length 1.
    rank = {}
    for z in product(range(3), repeat=6):
        s = sum(1 << i for i, t in enumerate(z) if t)
        d = sum(1 << i for i, t in enumerate(z) if t == 2)
        if d & thin:
            continue
        for v in range(64 if coords else 1):
            # A coordinate column acts as a loop at its vertex.
            # The full generic cycle is unbalanced even with no doubled side.
            rank[s | d << 6 | v << 12] = (
                6 if s == ALL else 6 - sum(not (p & (d | v)) for p in COMP[s])
            )
    flats = [[] for _ in range(7)]
    for f, r in rank.items():
        s, d, v = f & ALL, (f >> 6) & ALL, f >> 12
        inc = ((ALL ^ s) | ((s ^ d) & ~thin) << 6
               | ((ALL ^ v) << 12 if coords else 0))
        if all(rank[f | b] > r for b in bits(inc)):
            flats[r].append(f)
    assert flats[0] == [0] and len(flats[6]) == 1
    up = {}
    for r in range(6):
        for f in flats[r]:
            up[f] = [(g, 1 << (j - 1), (g ^ (g >> 6)) & ALL)
                     for j in range(r + 1, 6) for g in flats[j] if f & g == f]
    counts = [[0] * 64 for _ in range(32)]
    def walk(f, ranks, visited):
        counts[ranks][visited] += 1
        for g, b, singleton in up[f]:
            walk(g, ranks | b, visited | singleton)
    walk(0, 0, 0)
    print("generic flat types by rank:", list(map(len, flats)),
          "type flags:", sum(map(sum, counts)), flush=True)
    return counts

def gamma(f):
    beta = f[:]
    for i in range(5):
        for t in range(32):
            if t & (1 << i):
                beta[t] -= beta[t ^ (1 << i)]
    return tuple(sum(beta[31 ^ s] for s in range(16)
                     if not (s & (s << 1)) and s.bit_count() == k)
                 for k in range(3))

def gamma_columns(flags):
    return [gamma([row[s] for row in flags]) for s in range(64)]

def subset_flags(j, t):
    n, prev = 1, 0
    for b in bits(t):
        k = b.bit_length()
        n *= comb(j - prev, k - prev)
        prev = k
    return n

delta = gamma([0 if t < 16 else subset_flags(6, t ^ 16) - 6 * subset_flags(5, t ^ 16)
               for t in range(32)])
print("gamma change per balanced cycle:", delta)
B = gamma_columns(flags(False))
G = gamma_columns(flags(True))

def evalcols(C, lengths):
    weights = [prod(lengths[b.bit_length()-1] for b in bits(s)) for s in range(64)]
    return tuple(sum(w * c[j] for w, c in zip(weights, C)) for j in range(3))

def disc(g):
    a, b, c = g
    return b*b - 4*a*c

for lengths in [(2,)*6, (5,)*6, (2,3,5,7,11,13), (2,20,2,20,2,20)]:
    k = prod(lengths) // lcm(*lengths)
    b = evalcols(B, lengths)
    g = evalcols(G, lengths)
    h = tuple(x + k*y for x,y in zip(g,delta))
    print("lengths", lengths, "bicircular (gamma,D)", b, disc(b),
          "gain generic", g, "K", k, "specialized (gamma,D)", h, disc(h))

v = [disc(evalcols(B, (2,3,5,7,11,2+i))) for i in range(3)]
q = (v[2] - 2*v[1] + v[0]) // 2
print("bicircular D in t=n6-2, low to high:", (v[0], v[1]-v[0]-q, q))

def shift(C, h):
    # Substitute length_i = h + y_i. Columns index squarefree y monomials.
    P = [list(c) for c in C]
    for i in range(6):
        b = 1 << i
        for s in range(64):
            if not s & b:
                for j in range(3):
                    P[s][j] += h*P[s | b][j]
    return P

def sep(name, *ends):
    # A common negative value of gamma(-1/d) certifies two real negative
    # gamma roots for every specialization, since a,c > 0.
    good = []
    for d in range(1,151):
        vals = [[d*d*a - d*b + c for a,b,c in C] for C in ends]
        if all(max(v) <= 0 and v[0] < 0 for v in vals):
            good.append(d)
    print(name, "integer separating denominators:", good)
    if good:
        d = good[len(good)//2]
        for C in ends:
            vals = [d*d*a - d*b + c for a,b,c in C]
            print("  d =", d, "max coefficient by monomial degree 0..6:",
                  [max(x for s,x in enumerate(vals) if s.bit_count()==k)
                   for k in range(7)])
    return bool(good)

code3 = [sum(3**(b.bit_length()-1) for b in bits(s)) for s in range(64)]
def polar(P,Q):
    # D(P,Q), the symmetric polarization of b^2-4ac.
    out = [0]*729
    for s,(a,b,c) in enumerate(P):
        for t,(A,B,C) in enumerate(Q):
            out[code3[s]+code3[t]] += b*B-2*(a*C+c*A)
    return out

def summarize(P,Q):
    v = polar(P,Q)
    return (v[0], min(v), sum(x<0 for x in v), sum(x>0 for x in v))

P = shift(B,2)
sep("bicircular lengths >= 2", P)
print("bicircular D (constant,min,#neg,#pos):", summarize(P,P))
for h in (2,1):
    P = [[6*x for x in c] for c in shift(G,h)]
    # K <= U = (sum_i prod_{j!=i} m_j)/6, including unequal orders.
    # Check the two endpoints of 6*gamma in K, namely K=0 and K=U.
    Q = []
    for s,c in enumerate(P):
        k = s.bit_count()
        u6 = (6-k)*h**(5-k) if k <= 5 else 0
        Q.append([x + u6*y for x,y in zip(c,delta)])
    sep("gain orders >= "+str(h), P,Q)
    print("gain polarized D at (0,0), (0,U), (U,U); (constant,min,#neg,#pos):",
          summarize(P,P), summarize(P,Q), summarize(Q,Q))
```
