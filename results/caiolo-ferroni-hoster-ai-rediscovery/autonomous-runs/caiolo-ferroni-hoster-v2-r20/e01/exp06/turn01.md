```python
from itertools import product
from functools import cache
from math import comb, gcd, prod
from collections import Counter
from fractions import Fraction

I = range(4)
f = [0 if not j else 3 if j.bit_count() == 1 else
     (6 if j == 12 else 5) if j.bit_count() == 2 else 7 for j in range(16)]
assert all(f[a] + f[b] >= f[a & b] + f[a | b] for a, b in product(range(16), repeat=2))
assert all(f[a] <= f[a | b] for a, b in product(range(16), repeat=2))

@cache
def rank(c):
    return min(f[j] + sum(c[i] for i in I if not (j >> i & 1)) for j in range(16))

def flat_profiles(n):
    out = []
    for v in product(range(4), repeat=4):  # 3 denotes a whole block
        c = tuple(n[i] if v[i] == 3 else v[i] for i in I)
        r = rank(c)
        if all(v[i] == 3 or rank(c[:i] + (c[i]+1,) + c[i+1:]) > r for i in I):
            out.append((r, v))
    return sorted(out)

V = flat_profiles((3,)*4)
assert V == flat_profiles((6,7,8,9))
print("Flat-profile counts by rank:", sorted(Counter(r for r,v in V).items()))
lower = [[j for j,(s,u) in enumerate(V[:k]) if all(u[i] <= v[i] for i in I)]
         for k,(r,v) in enumerate(V)]

@cache
def gamma(n):
    # Propositions 4.6 and 4.7: invert (F*)^-1 downward, then H*=F* (zeta^rev)^sgn.
    choices = [(0,1,2,t) for t in n]
    C = [[[comb(q[a],q[b]) if b <= a else 0 for b in range(4)]
          for a in range(4)] for q in choices]
    F = [[1]]
    for k,(r,v) in enumerate(V[1:], 1):
        A = [[0]*(s+1) for s in range(r)]
        for j in lower[k]:
            s,u = V[j]
            m = prod(C[i][v[i]][u[i]] for i in I)
            for h,z in enumerate(F[j]):
                A[s][h] += m*z
        row = [0]*(r+1)
        for s,poly in enumerate(A):
            d = r-s
            for h,z in enumerate(poly):
                w = z if d % 2 else -z
                for l in range(d+1):
                    row[h+l] += w
        F.append(row)
    H = F[-1].copy()
    for s,poly in enumerate(A):
        d = 7-s
        for h,z in enumerate(poly):
            H[h+d] += (-1)**d * z
    assert H[7] == 0 and H[:7] == H[:7][::-1]
    g = []
    for h in range(4):
        g.append(H[h] - sum(z*comb(6-2*j,h-j) for j,z in enumerate(g)))
    return tuple(g)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*d*b**3 - 27*a*a*d*d + 18*a*b*c*d

for m,n in [(3,3),(3,9),(9,3),(9,9),(3,1000),(1000,3)]:
    g = gamma((m,m,n,n))
    print("Paired", (m,n), "gamma", g, "discriminant", disc(g))

# Tensor interpolation in ordinary powers of y_i=n_i-3.
E = list(product(range(3), repeat=4))
T = {e:gamma(tuple(3+x for x in e)) for e in E}
rows = [(2,0,0),(-3,4,-1),(1,-2,1)]  # twice the inverse evaluation matrix
for i in I:
    T = {e:tuple(sum(rows[e[i]][k]*T[e[:i]+(k,)+e[i+1:]][j] for k in range(3))
                for j in I) for e in E}
div = gcd(16, *(v for g in T.values() for v in g))
scale = 16//div
def pack(e):
    return sum(v*32**i for i,v in enumerate(e))
def unpack(k):
    return tuple(k//32**i % 32 for i in I)
P = [{pack(e):T[e][j]//div for e in E if T[e][j]} for j in I]

def evaluate(p, y):
    return sum(c*prod(t**k for t,k in zip(y,unpack(e))) for e,c in p.items())

for n in [(4,9,7,12),(21,3,18,4)]:
    g = gamma(n)
    assert [scale*t for t in g] == [evaluate(p,tuple(t-3 for t in n)) for p in P]
    print("Independent", n, "gamma", g, "discriminant", disc(g))

def mul(p,q):
    r = {}
    for i,a in p.items():
        for j,b in q.items():
            r[i+j] = r.get(i+j,0) + a*b
    return r
def lin(terms):
    out = {}
    for z,p in terms:
        for i,v in p.items():
            out[i] = out.get(i,0) + z*v
    return {i:v for i,v in out.items() if v}
def disc_poly(P):
    a,b,c,d = P
    bc,ad = mul(b,c),mul(a,d)
    return lin([(1,mul(bc,bc)),(-4,mul(mul(a,c),mul(c,c))),
                (-4,mul(mul(b,d),mul(b,b))),(-27,mul(ad,ad)),(18,mul(ad,bc))])
def paired(p):
    q = {}
    for k,v in p.items():
        a,b,c,d = unpack(k)
        i = pack((a+b,c+d))
        q[i] = q.get(i,0)+v
    return q
def stats(p):
    vals = list(p.values())
    return (len(vals),sum(v<0 for v in vals),min(vals),p.get(0,0))

print("Interpolation represents", scale, "* gamma; stats=(nonzeros, negatives, minimum nonzero coefficient, constant)")
for label, polys in [("paired",[paired(p) for p in P]),("independent",P)]:
    D = disc_poly(polys)
    print(label, "gamma stats", [stats(p) for p in polys])
    print(label, "discriminant stats", stats(D))
    assert D[0] == scale**4 * disc(gamma((3,)*4))

# Look for two rational test points separating the three roots for ALL sizes.
Q = sorted({Fraction(p,q) for p in range(1,17) for q in range(1,65)},
           key=lambda s:(s.numerator+s.denominator,s.denominator))
def signed_test(s,sign):
    p,q = s.numerator,s.denominator
    Z = lin([(sign*(-p)**j*q**(3-j),P[j]) for j in I])
    return stats(Z) if Z.get(0,0)>0 and min(Z.values())>=0 else None
for s in Q:
    lo = signed_test(s,-1)
    if lo is not None:
        for t in Q:
            if t > s and (hi := signed_test(t,1)) is not None:
                print("Uniform separators: -%s and -%s; signed cleared numerator stats:"%(s,t),lo,hi)
                break
        else:
            continue
        break
else:
    print("No common separators on rational search grid.")
```
