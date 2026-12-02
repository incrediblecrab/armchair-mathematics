```python
from functools import cache
from math import comb
import sympy as sp

@cache
def S(b, s):
    if s < 0 or s > b:
        return 0
    if b == s:
        return 1
    if s == 0:
        return 0
    return S(b-1, s-1) + s*S(b-1, s)

@cache
def jump(b, k, j):
    # Output (new marked count, exponent of m, multiplicity).
    s, v = b-j, b-k
    terms = []
    for h in range(max(0, v-2*j), min(v, s)+1):
        ways = comb(v, h)*sum((-1)**a * comb(v-h, a)*S(b-h-a, s-h-a)
                               for a in range(min(v-h, s-h)+1))
        if ways:
            terms.append((s-h, j, ways))
    for z in range(1, j+1):
        ways = (k if z == 1 else comb(b, z))*S(b-z, s)
        if ways:
            terms.append((s, j-z, ways))
    return terms

@cache
def trans(b, k, j, m):
    out = {}
    for u, e, c in jump(b, k, j):
        out[u] = out.get(u, 0) + c*m**e
    return tuple(out.items())

@cache
def p(j):
    # [j+1]_x/(1+x)^j in the coordinate t=x/(1+x)^2.
    return tuple((-1)**i * comb(j-i, i) for i in range(j//2+1))

@cache
def gamma(b, k, d, m):
    # d = remaining rank; the proper jumps are j<d even in a truncation.
    g = [(-1)**(d+1)*v for v in p(d-1)]
    for j in range(1, d):
        a = [0]*((d-j-1)//2+1)
        for u, c in trans(b, k, j, m):
            for i, v in enumerate(gamma(b-j, u, d-j, m)):
                a[i] += c*v
        for i, v in enumerate(a):
            for l, w in enumerate(p(j)):
                g[i+l] += (-1)**(j+1)*v*w
    return tuple(g)

def flag_gamma(n, k, r, m):
    # Independent evaluation by proper flags, subset inversion, and Thm 4.9.
    N = 1 << (r-1)
    last = [{k: 1}]
    f = [1]
    for mask in range(1, N):
        rank = mask.bit_length()
        prev = mask ^ (1 << (rank-1))
        old = prev.bit_length()
        row = {}
        for u, v in last[prev].items():
            for w, c in trans(n-old, u, rank-old, m):
                row[w] = row.get(w, 0) + c*v
        last.append(row)
        f.append(sum(row.values()))
    for i in range(r-1):
        for mask in range(N):
            if mask & (1 << i):
                f[mask] -= f[mask ^ (1 << i)]
    g = [0]*((r-1)//2+1)
    for mask in range(N//2):
        if not (mask & (mask << 1)):
            g[mask.bit_count()] += f[N-1-mask]
    return tuple(g)

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return out

M, t = sp.symbols("m t")
assert gamma(6,6,6,1) == (720,11498,14424)
print("rank six: real roots of discriminant in m, isolated with multiplicities; sign at m=2")
for k in range(1,7):
    G = [gamma(6,k,6,m) for m in range(2,8)]
    assert G[1] == flag_gamma(6,k,6,3)
    # Each flag has total phase exponent <=5, its last proper rank.
    basis = [sp.prod(M-2-j for j in range(i))/sp.factorial(i) for i in range(6)]
    polys = [sp.expand(sum(c*w for c,w in zip(differences(list(values)),basis)))
             for values in zip(*G)]
    D = sp.Poly(disc(polys), M)
    print(k, "g(3)=", G[1], "D(2)=", D.eval(2), "roots=",
          D.intervals(eps=sp.Rational(1,10000)), "min shifted coeff=",
          min(D.shift(2).all_coeffs()), flush=True)

print("rank seven, one coordinate deleted:")
for n in (7,8,12,24):
    g = gamma(n,n-1,7,2)
    assert g == flag_gamma(n,n-1,7,2)
    print(n, "g(2)=", g, "disc=", disc(g), flush=True)

# For fixed proper rank <=6 at most 12 original coordinates are involved
# in a zero part or nonsingleton free block. Thus each flag count is a
# polynomial of degree <=12 in n and <=6 in m when k=n-1. The cubic
# discriminant has bidegree <=(48,24). Compute its entire Newton table
# at (7,2), not just its values on the integer interpolation grid.
def cubic_D(n,m):
    return disc(gamma(n,n-1,7,m))
rows = [differences([cubic_D(n,m) for m in range(2,27)]) for n in range(7,56)]
table = list(zip(*(differences(list(col)) for col in zip(*rows))))
flat = [c for row in table for c in row]
print("mixed differences of D: shape", (len(table),len(table[0])),
      "negative", sum(c<0 for c in flat), "zero", flat.count(0),
      "min",min(flat), "corner",table[0][0], flush=True)
for n,m in [(56,27),(75,81)]:
    assert cubic_D(n,m) == sum(c*comb(n-7,i)*comb(m-2,j)
                               for i,row in enumerate(table) for j,c in enumerate(row))

print("higher full ranks: exact square-free Sturm counts on (-infinity,0)")
for r in range(8,16):
    counts = {}
    bad = []
    for k in range(1,r+1):
        for m in (2,3,4,8,32,128):
            g = gamma(r,k,r,m)
            P = sp.Poly.from_list(list(reversed(g)),t,domain=sp.ZZ)
            Q = P.sqf_part()
            nr = int(Q.count_roots(-sp.oo,0))
            counts[(P.degree(),Q.degree(),nr)] = counts.get((P.degree(),Q.degree(),nr),0)+1
            if nr != Q.degree() or P.eval(0) == 0:
                bad.append((k,m,g))
    print(r, counts, "exceptions",bad[:2], flush=True)
```
