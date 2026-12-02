```python
from math import comb, factorial
from collections import Counter
import sympy as S

t = S.symbols("t")
pairs = [3 << (2*i) for i in range(4)]
nonbases = {pairs[i] | pairs[j] for i in range(4) for j in range(i+1, 4)
            if (i, j) != (2, 3)}

def rank(F):
    return 3 if F in nonbases else min(4, F.bit_count())

flats = sorted((F for F in range(256)
                if all(rank(F | (1 << i)) > rank(F)
                       for i in range(8) if not F & (1 << i))),
               key=lambda F: (rank(F), F))
below = {F: [G for G in flats if G & F == G] for F in flats}
mu = {}
for F in flats:
    for G in below[F]:
        mu[G, F] = (1 if G == F else
                    -sum(mu[G, H] for H in below[F] if H != F and G & H == G))
        assert (-1)**(rank(F)-rank(G))*mu[G, F] > 0
assert len(flats) == 79

def typ(F):
    return (rank(F), F.bit_count())

# Compress only after checking that every flat of a type has the same weights.
weights, initial = {}, {}
for F in flats:
    w = Counter()
    for G in below[F]:
        w[typ(G)] += abs(mu[G, F])
    T = typ(F)
    assert w == weights.setdefault(T, w)
    assert abs(mu[0, F]) == initial.setdefault(T, abs(mu[0, F]))
print("Vamos flat types:", sorted(Counter(map(typ, flats)).items()))
print("top lower-type weights:", sorted(weights[typ(255)].items()))

def gaussian(q):
    B = [[1]]
    for a in range(1, 10):
        row = B[-1]
        B.append([1]+[row[b-1]+q**b*row[b] for b in range(1, a)]+[1])
    return B

def chow(q):
    B = gaussian(q)
    D = {}
    for a in range(10):
        for T in sorted(weights):
            n = a+T[0]
            h = [0]*max(n, 1)
            h[0] = q**comb(a, 2)*initial[T]
            for b in range(a+1):
                scale = B[a][b]*q**comb(a-b, 2)
                for U, w in weights[T].items():
                    d = a-b+T[0]-U[0]
                    if d < 2:
                        continue
                    for j, v in enumerate(D[b, U]):
                        c = scale*w*v
                        for i in range(1, d):
                            h[j+i] += c
            D[a, T] = h
    return D

def gamma(h):
    h = h[:]
    n = len(h)-1
    c = []
    for i in range(n//2+1):
        c.append(h[i])
        for j in range(n-2*i+1):
            h[i+j] -= c[-1]*comb(n-2*i, j)
    assert not any(h)
    return tuple(c)

# Independent check of all 790 states at q=2, directly inverting the
# reduced sign-twisted reverse characteristic kernel, including rank-one gaps.
def verify_from_definitions(q):
    B, compressed = gaussian(q), chow(q)
    H, K = {}, {}
    for F in flats:
        for G in below[F]:
            e = rank(F)-rank(G)
            rev = [0]*(e+1)
            for J in below[F]:
                if J & G == G:
                    rev[rank(J)-rank(G)] += mu[G, J]
            for k in range(10):
                if k+e:
                    assert sum(rev) == 0
                    s = 0
                    coeff = []
                    for v in rev[:-1]:
                        s -= v
                        coeff.append((-1)**(k+e)*s)
                    K[k, G, F] = coeff
                rev = [v-q**k*w for v,w in zip(rev+[0], [0]+rev)]
    for a in range(10):
        for F in flats:
            n = a+rank(F)
            h = [0]*n if n else [1]
            for b in range(a+1):
                for G in below[F]:
                    if (a, F) == (b, G):
                        continue
                    for j, v in enumerate(H[b, G]):
                        for i, w in enumerate(K[a-b, G, F]):
                            h[i+j] += B[a][b]*v*w
            assert h == compressed[a, typ(F)]
            H[a, F] = h
    print("definition-level state comparisons:", len(H))

def powers(vals):
    dif, a = list(vals), []
    while dif:
        u, r = divmod(dif[0], factorial(len(a)))
        assert r == 0
        a.append(u)
        dif = [v-u for u, v in zip(dif, dif[1:])]
    p = [a[-1]]
    for k in reversed(range(len(a)-1)):
        p = [a[k]-k*p[0]]+[p[j-1]-k*p[j] for j in range(1, len(p))]+[p[-1]]
    return p

def val(p, q):
    v = 0
    for a in reversed(p):
        v = q*v+a
    return v

def poly(c):
    return S.Poly.from_list(list(reversed(c)), t, domain=S.ZZ)

def sturm(c):
    f = poly(c).sqf_part().to_field()
    seq = f.sturm()
    left = [int(S.sign(p.LC()))*(-1)**p.degree() for p in seq]
    right = [int(S.sign(p.eval(0))) for p in seq]
    def V(a):
        s = [i for i in a if i]
        return sum(i != j for i,j in zip(s, s[1:]))
    return f.degree(), V(left), V(right), left, right

verify_from_definitions(2)
# Each Gamma coefficient has q-degree <= binom(9,2)=36 by the recurrence.
top = typ(255)
C = [powers(col) for col in zip(*(gamma(chow(q)[9, top]) for q in range(37)))]
def at(q):
    return tuple(val(col, q) for col in C)

for q in (37, 64):
    assert at(q) == gamma(chow(q)[9, top])
print("Gamma coefficient (q-degree, leading coefficient):",
      [(max(i for i,v in enumerate(col) if v), next(v for v in reversed(col) if v))
       for col in C])
for k in (1, 2, 3, 4, 5, 6, 8, 12, 16, 24, 32):
    q = 2**k
    c = at(q)
    res = sturm(c)
    if k == 1 or res[1]-res[2] < res[0]:
        print("PG(8,2^k) + V8: k =", k, "Gamma ascending", c, "Sturm", res)
    if res[1]-res[2] < res[0]:
        raise SystemExit
print("Sturm at all sampled k:", res[:3])

# Is there any boundary at all for real q >= 2?  Disc_t of a sextic
# has coefficient-degree 10, hence q-degree <= 360.
def disc(q):
    c = at(q)
    assert c[6] != 0
    return int(poly(c).discriminant())

for name, func, bound in (("LC", lambda q: at(q)[6], 36),
                          ("Gamma(0)", lambda q: at(q)[0], 36),
                          ("discriminant", disc, 360)):
    coeff = powers([func(q) for q in range(2, bound+3)])
    assert val(coeff, bound+7) == func(bound+9)
    print(name, "in powers of q-2: degree, #positive, #negative, sign at 0:",
          max(i for i,v in enumerate(coeff) if v), sum(v>0 for v in coeff),
          sum(v<0 for v in coeff), int(S.sign(coeff[0])))
    if any(v<0 for v in coeff):
        print("nonnegative boundary isolators in q-2:",
              poly(coeff).sqf_part().intervals(inf=0, eps=S.Rational(1,16)))
```
