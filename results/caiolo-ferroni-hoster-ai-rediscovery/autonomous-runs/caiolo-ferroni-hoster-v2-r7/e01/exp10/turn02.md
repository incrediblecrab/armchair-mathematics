```python
from itertools import product
from math import comb, gcd, lcm, prod

A = 63

def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b

def components(s):
    parts = [1 << i for i in range(6)]
    for b in bits(s):
        j = b.bit_length() % 6
        p = next(p for p in parts if p & b)
        q = next(q for q in parts if q & (1 << j))
        if p != q:
            parts.remove(p)
            parts.remove(q)
            parts.append(p | q)
    return parts

comp = [components(s) for s in range(64)]

def gamma(f):
    h = f[:]
    for b in (1, 2, 4, 8, 16):
        for s in range(32):
            if s & b:
                h[s] -= h[s ^ b]
    return tuple(sum(h[31 ^ s] for s in range(16)
                     if not (s & (s << 1)) and s.bit_count() == k)
                 for k in range(3))

def columns(axes, thin):
    rank = {}
    for z in product(*[range(2 if thin >> i & 1 else 3) for i in range(6)]):
        s = sum(1 << i for i, t in enumerate(z) if t)
        d = sum(1 << i for i, t in enumerate(z) if t == 2)
        for v in range(64 if axes else 1):
            rank[s | d << 6 | v << 12] = (
                6 if s == A else 6 - sum(not (p & (d | v)) for p in comp[s])
            )
    levels = [[] for _ in range(7)]
    for f, r in rank.items():
        s, d, v = f & A, (f >> 6) & A, f >> 12
        inc = (A ^ s) | (((s ^ d) & ~thin) << 6)
        if axes:
            inc |= (A ^ v) << 12
        if all(rank[f | b] > r for b in bits(inc)):
            levels[r].append(f)
    assert levels[0] == [0] and len(levels[6]) == 1
    up = {f: [(g, 1 << (j-1), (g ^ (g >> 6)) & A & ~thin)
              for j in range(r+1, 6) for g in levels[j] if f & g == f]
          for r in range(6) for f in levels[r]}
    F = [[0]*32 for _ in range(64)]
    def walk(f, t, s):
        F[s][t] += 1
        for g, b, u in up[f]:
            walk(g, t | b, s | u)
    walk(0, 0, 0)
    return [gamma(f) for f in F]

def orbit(s):
    return {sum(1 << ((j + e*i) % 6) for i in range(6) if s >> i & 1)
            for e in (-1, 1) for j in range(6)}

def shift_scalar(C, h):
    P = [100*a - 10*b + c for a,b,c in C]
    for b in bits(A):
        for s in range(64):
            if not (s & b):
                P[s] += h*P[s | b]
    return P

def degrees(P):
    return [max(P[s] for s in range(64) if s.bit_count() == k) for k in range(7)]

def u(j,t):
    n = 1
    for b in reversed(list(bits(t))):
        k = b.bit_length()
        n *= comb(j,k)
        j = k
    return n

delta = gamma([0 if t < 16 else u(6,t-16) - 6*u(5,t-16) for t in range(32)])
assert delta == (-1,-52,-136)

reps = [s for s in range(64) if s == min(orbit(s))]
assert sum(len(orbit(s)) for s in reps) == 64
G = columns(True, 0)
maxB = [None]*7
for thin in reps:
    C = columns(False,thin)
    P = shift_scalar(C,2)
    for s, v in enumerate(P):
        if not (s & thin):
            k = s.bit_count()
            maxB[k] = v if maxB[k] is None else max(maxB[k],v)
    if thin:
        # Verify the gain polynomial at order 1 coefficient by coefficient,
        # using true one-column sides rather than interpolated flats.
        expected = [[0]*3 for _ in range(64)]
        for s, c in enumerate(G):
            for j in range(3):
                expected[s & ~thin][j] += c[j]
        assert [tuple(c) for c in expected] == columns(True,thin)
print("Thin-side masks checked up to dihedral symmetry:", reps)
print("Bicircular: max coefficient by degree of 100a-10b+c, all thin patterns:", maxB)
P = [6*v for v in shift_scalar(G,1)]
# q(delta)=284. K <= U=(sum_i prod_{j!=i} m_j)/6.
Q = [v + 284*(6-s.bit_count()) for s,v in enumerate(P)]
print("Gain: max coefficients of 6(100a-10b+c), m=1+y, at K=0,U:",
      degrees(P), degrees(Q))

def corrected(m):
    w = [prod(m[b.bit_length()-1] for b in bits(s)) for s in range(64)]
    K = prod(m)//lcm(*m)
    return tuple(sum(z*c[j] for z,c in zip(w,G)) + K*delta[j] for j in range(3))

# Independent verification: actual rational column spans, then Definitions
# 2.4, 2.8 and 3.1. No flag formula or balanced-cycle correction in this path.
def vector_flats(m):
    V = [tuple(int(i==j) for j in range(6)) for i in range(6)]
    for i, order in enumerate(m):
        assert order in (1,2)
        for gain in (1,-1)[:order]:
            V.append(tuple(int(j==i)-gain*int(j==(i+1)%6) for j in range(6)))
    level = {0: ()}
    flats, ranks = [], []
    for r in range(7):
        nxt = {}
        for f, basis in level.items():
            flats.append(f)
            ranks.append(r)
            extensions = {}
            for j, v in enumerate(V):
                if f >> j & 1:
                    continue
                for p, row in basis:
                    if v[p]:
                        v = tuple(row[p]*x-v[p]*y for x,y in zip(v,row))
                p = next(k for k,x in enumerate(v) if x)
                g = gcd(*v)*(1 if v[p]>0 else -1)
                key = (p,tuple(x//g for x in v))
                extensions[key] = extensions.get(key,0) | (1 << j)
            for key, new in extensions.items():
                nxt.setdefault(f | new, tuple(sorted((*basis,key))))
        level = nxt
    assert not level and flats[-1] == (1 << len(V))-1
    return flats, ranks

def incidence_H(m):
    flats, r = vector_flats(m)
    N = len(flats)
    up = [[j for j in range(i+1,N) if f & flats[j] == f] for i,f in enumerate(flats)]
    H = [None]*N
    H[-1] = [1]
    for i in reversed(range(N-1)):
        H[i] = [0]*(6-r[i])
        chi = {j:[1]+[0]*(r[j]-r[i]) for j in up[i]}
        for j in up[i]:
            d = r[j]-r[i]
            v = chi[j]
            mu = -sum(v)
            v[d] = mu
            for k in up[j]:
                chi[k][d] += mu
            # v indexes chi^rev by ascending powers. Coefficient l of
            # its quotient by (x-1) is minus the partial sum through l.
            coeff = 0
            for ell in range(d):
                coeff -= (-1)**d*v[ell]
                for h, val in enumerate(H[j]):
                    H[i][ell+h] += coeff*val
    return [r.count(k) for k in range(7)], H[0]

for m in [(1,)*6, (1,2,1,2,1,2), (2,)*6]:
    a,b,c = corrected(m)
    levels, H = incidence_H(m)
    half = [a,5*a+b,10*a+3*b+c]
    assert H == half + half[::-1]
    print("Direct incidence check", m, "flats by rank", levels,
          "H* low to high", H, "gamma",(a,b,c),"D",b*b-4*a*c)
```
