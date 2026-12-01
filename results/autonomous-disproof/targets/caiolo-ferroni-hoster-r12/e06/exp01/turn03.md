```python
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial
import sympy as sp

# An asymmetric two-plane checkpoint in PG(3,3), with 3, 6, 4
# points on the intersection line and the two plane complements.
A = [(0,0),(1,0),(0,1),(1,1),(2,0),(0,2)]
B = [(0,0),(1,0),(0,1),(2,2)]
points = ([(1,0,0,0),(0,1,0,0),(1,1,0,0)]
          + [(a,b,1,0) for a,b in A] + [(a,b,0,1) for a,b in B])
n = len(points)
E = (1 << n)-1
r = n-4
def insert(basis, vec):
    v = list(vec)
    for i,w in enumerate(basis):
        if not v[i]:
            continue
        if w is None:
            v = tuple((pow(v[i],-1,3)*a) % 3 for a in v)
            return basis[:i]+(v,)+basis[i+1:]
        k = v[i]
        v = [(a-k*b) % 3 for a,b in zip(v,w)]
    return basis

bases = [(None,)*4]
rank = [0]
for S in range(1,E+1):
    e = S & -S
    bas = insert(bases[S^e],points[e.bit_length()-1])
    bases.append(bas)
    rank.append(sum(w is not None for w in bas))
assert rank[E] == 4 and all(rank[E^(1<<i)] == 4 for i in range(n))
assert all(rank[(1<<i)|(1<<j)] == 2 for i,j in combinations(range(n),2))
dr = [S.bit_count()+rank[E^S]-4 for S in range(E+1)]
cl = []
for S in range(E+1):
    T,missing = S,E^S
    while missing:
        e = missing & -missing
        missing ^= e
        if dr[S|e] == dr[S]:
            T |= e
    cl.append(T)
flats = [S for S in range(E+1) if S == cl[S]]
assert cl[0] == 0

def upper_mobius(F):
    # Subset cancellation: summing these numbers below T gives
    # sum_{X subset T-F} (-1)^|X|, the defining Mobius recurrence.
    mu = Counter()
    missing = E^F
    X = missing
    while True:
        mu[cl[F|X]] += (-1)**X.bit_count()
        if X == 0:
            return mu
        X = (X-1)&missing

# Independent literal reduced-kernel inversion, evaluated at r integers.
# m_u(a) = sum_{t>=u} (-1)^rk(u,t) H*_{t,E}(a). Interchanging u,t
# in chi^rev_{s,t}(a) = sum_{u in [s,t]} mu(s,u) a^rk(s,u)
# avoids constructing a polynomial for each of the intervals.
args = list(range(0,-r,-1))
h = {E:[1]*r}
m = {E:[1]*r}
for F in reversed(flats[:-1]):
    mu = upper_mobius(F)
    assert mu[F] == 1 and sum(mu.values()) == 0
    z = [0]*r
    v = [0]*r
    for U,c in mu.items():
        if U == F:
            continue
        k = dr[U]-dr[F]
        s = (-1)**k
        for j,a in enumerate(args):
            z[j] += s*h[U][j]
            v[j] += c*(-a)**k*m[U][j]
    out = [divmod(b+c,a-1) for a,b,c in zip(args,z,v)]
    assert all(rem == 0 for val,rem in out)
    h[F] = [val for val,rem in out]
    m[F] = [b+c for b,c in zip(z,h[F])]

x = sp.Symbol("x")
H = sp.Poly(sp.interpolate(list(zip(args,h[0])),x),x,domain=sp.ZZ)
hc = [int(H.nth(i)) for i in range(r)]
assert H.degree() == r-1 and hc == hc[::-1]

# Count maximal flags by profile, without ever listing all flags.
counts = {0:Counter({():1})}
for F in flats[:-1]:
    covers = {cl[F | (1<<i)] for i in range(n) if not F & (1<<i)}
    for U in covers:
        assert dr[U] == dr[F]+1
        dest = counts.setdefault(U,Counter())
        a = (U^F).bit_count()
        for b,c in counts[F].items():
            dest[b+(a,)] += c
types = counts[E]
family = Counter()
for b,c in types.items():
    family[(b[-1],tuple(sorted(a for a in b[:-1] if a != 1)))] += c

# Recompute the profile contributions using unscaled rational gap weights;
# polynomial multiplication here is ordinary coefficient arithmetic.
def contribution(b):
    def compute(j,final):
        out = [Q(0)]*(j+1-final)
        L,prob = 0,Q(1)
        for i in range(j-1,-1,-1):
            L += b[i]
            prob *= Q(b[i],L)
            k = j-i
            for u,coef in enumerate(aug[i]):
                v = (-1)**(k+1)*prob*coef
                for l in range(k+1-final):
                    out[u+l] += v
        return out
    aug = [[Q(1)]]
    for j in range(1,len(b)):
        aug.append(compute(j,False))
    return compute(len(b),True)

check = [Q(0)]*r
for b,c in types.items():
    for k,a in enumerate(contribution(b)):
        check[k] += c*a
assert check == hc

def gamma(h):
    s = len(h)-1
    g = []
    for k in range(s//2+1):
        g.append(h[k]-sum(a*comb(s-2*i,k-i) for i,a in enumerate(g)))
    return tuple(g)
g = gamma(hc)
seq = H.sqf_part().sturm()
def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a,b in zip(signs,signs[1:]))
V = [variations([sp.sign(P.LC())*(-1)**P.degree() for P in seq]),
     variations([sp.sign(P.eval(0)) for P in seq]),
     variations([sp.sign(P.LC()) for P in seq])]
assert H.gcd(H.diff()).degree() == 0 and V[0]-V[1] == H.degree()
print("n,dual rank,flat counts by rank",n,r,sorted(Counter(dr[F] for F in flats).items()))
print("realized profiles,maximal flags,flag counts by (last,earlier exceptions)",
      len(types),sum(types.values()),sorted(family.items()))
print("ascending H*, G",hc,g)
print("square-free H* Sturm variations (-inf,0,+inf)",V)

def profiles():
    yield (1,)*(r-1)+(5,)
    for a,z in ((2,4),(3,3)):
        for i in range(r-1):
            b = [1]*(r-1)+[z]
            b[i] = a
            yield tuple(b)
    for i,j in combinations(range(r-1),2):
        b = [1]*(r-1)+[3]
        b[i] = b[j] = 2
        yield tuple(b)

rows = []
allI = []
for b in profiles():
    G = [factorial(n)*a for a in gamma(contribution(b))]
    assert all(a.denominator == 1 and a > 0 for a in G)
    P = sp.Poly.from_list(list(map(int,reversed(G))),x,domain=sp.ZZ)
    rows.append(P)
    iso = P.intervals(eps=sp.Rational(1,2**30))
    assert len(iso) == P.degree() and all(m == 1 and hi < 0 for (lo,hi),m in iso)
    allI.append([I for I,m in iso])
d = rows[0].degree()
sep = []
for j in range(d-1):
    l = max(I[j][1] for I in allI)
    h = min(I[j+1][0] for I in allI)
    assert l < h
    D = 1
    while sp.floor(l*D)+1 >= h*D:
        D *= 2
    sep.append((sp.floor(l*D)+1)/D)
margin = [min((-1)**(d-j-1)*P.eval(y)*sp.denom(y)**d for P in rows)
          for j,y in enumerate(sep)]
assert min(margin) > 0
print("all",len(rows),"profiles: separators",sep)
print("minimum sign-corrected denominator-cleared n!G at each separator",margin)
```
