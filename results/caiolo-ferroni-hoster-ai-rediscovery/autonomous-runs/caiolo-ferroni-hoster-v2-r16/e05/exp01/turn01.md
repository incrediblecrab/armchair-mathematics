```python
from functools import cache
from math import comb
from collections import Counter
import sympy as sp

x = sp.Symbol("x")

def solve(v, terms):
    # Compute (1-x)H first, so multiplying by 1+...+x^d takes two shifts.
    z = [0] * (v + 2)
    z[v] = (-1)**v
    z[v+1] = -z[v]
    for d, mult, h in terms:
        c = (-1)**(d+1) * mult
        for a, b in enumerate(h):
            z[a] += c*b
            z[a+d+1] -= c*b
    for a in range(1, len(z)):
        z[a] += z[a-1]
    assert z[-1] == 0
    if v == 0:
        return (1,)
    assert z[-2] == 0 and z[:v] == z[:v][::-1]
    return tuple(z[:v])

# A dual flat is the complement of a cyclic restriction of the primal.
# The corank of the dual flat is the nullity of that restriction.
@cache
def rank(i, j):
    return min(3, min(2, i) + j)

@cache
def cyclic(i, j):
    r = rank(i, j)
    return (not i or rank(i-1, j) == r) and (not j or rank(i, j-1) == r)

@cache
def h(i, j):
    r = rank(i, j)
    if i and rank(i-1, j) < r:
        return h(i-1, j)
    if j and rank(i, j-1) < r:
        return h(i, j-1)
    v = i+j-r
    return solve(v, (
        (v-(a+b-rank(a,b)), comb(i,a)*comb(j,b), h(a,b))
        for a in range(i+1) for b in range(j+1)
        if (a,b) != (i,j) and cyclic(a,b)
    ))

def D(n, ell):
    return h(ell, n-ell)

def mixed(n, lengths):
    u = D(n, 2)
    return tuple(a + sum(m*(D(n,l)[i]-a) for l,m in lengths.items())
                 for i,a in enumerate(u))

def gamma(f):
    b = list(f)
    d = len(b)-1
    g = []
    for i in range(d//2+1):
        a = b[i]
        g.append(a)
        for j in range(d-2*i+1):
            b[i+j] -= a*comb(d-2*i,j)
    assert not any(b)
    return tuple(g)

def poly(f):
    return sp.Poly.from_list(list(reversed(f)), x, domain=sp.ZZ)

def direct(n, lines):
    # Independent labeled enumeration: use the dual rank axiom to find flats.
    E = (1 << n)-1
    masks = [sum(1 << i for i in L) for L in lines]
    assert all((L & K).bit_count() <= 1 for i,L in enumerate(masks) for K in masks[:i])
    def primal(S):
        k = S.bit_count()
        return k if k <= 2 else 2 if any((S & L) == S for L in masks) else 3
    r = [S.bit_count() - 3 + primal(E ^ S) for S in range(E+1)]
    flats = {}
    for F in range(E, -1, -1):
        rest = E ^ F
        if any(r[F | (1 << j)] == r[F] for j in range(n) if (rest >> j) & 1):
            continue
        def terms():
            t = rest
            while t:
                T = F | t
                if T in flats:
                    yield r[T]-r[F], 1, flats[T]
                t = (t-1) & rest
        flats[F] = solve(r[E]-r[F], terms())
    bottom = min(flats, key=int.bit_count)
    return flats[bottom], tuple(sorted(Counter(r[F] for F in flats).items()))

def plane3(k):
    L = [tuple(3*a+b for b in range(3)) for a in range(3)]
    L += [tuple(3*a+(m*a+b)%3 for a in range(3)) for m in range(3) for b in range(3)]
    L[0] += tuple(range(9,9+k))
    return L

examples = [(8, [(0,1,2,3), (0,4,5), (1,4,6)]),
            (9, [(0,1,2,3,4), (0,5,6,7), (1,5,8)]),
            (10, plane3(1)), (11, plane3(2))]
for n,L in examples:
    f, counts = direct(n,L)
    assert f == mixed(n, Counter(map(len,L)))
    print("labeled cross-check", n, sorted(map(len,L)), "flat counts", counts,
          "H*", f, "gamma", gamma(f))

def sign(z):
    return int(z > 0) - int(z < 0)

def sturm(f):
    a = poly(f).sqf_part()
    seq = [a]
    if a.degree():
        b = a.diff()
        seq.append(b)
        while b.degree() > 0:
            c = a.prem(b)
            if c.is_zero:
                break
            factor = -1 if b.LC() > 0 or (a.degree()-b.degree()+1)%2 == 0 else 1
            c = (c*factor).primitive()[1]
            seq.append(c)
            a,b = b,c
    def var(s):
        s = [j for j in s if j]
        return sum(i != j for i,j in zip(s,s[1:]))
    return (seq[0].degree(),
            var([sign(int(p.LC()))*(-1)**p.degree() for p in seq]),
            var([sign(int(p.TC())) for p in seq]),
            var([sign(int(p.LC())) for p in seq]))

for n in range(7, 27):
    u = D(n,2)
    total = comb(n,2)
    vertices = {}
    for l in range(2,n):
        c = comb(l,2)
        vertices[l] = poly(gamma(tuple(c*a+total*(b-a) for a,b in zip(u,D(n,l)))))
    m = (n-4)//2
    roots = {l:p.intervals(eps=sp.Rational(1,10**10)) for l,p in vertices.items()}
    bad = [l for l,R in roots.items() if len(R)!=m or any(k!=1 for _,k in R)]
    nonposconst = [l for l,p in vertices.items() if p.TC()<=0]
    nonposlead = [l for l,p in vertices.items() if p.LC()<=0]
    sep = []
    if not bad:
        for i in range(m-1):
            lo = max(R[i][0][1] for R in roots.values())
            hi = min(R[i+1][0][0] for R in roots.values())
            if lo >= hi:
                break
            sep.append((lo+hi)/2)
    print("vertices", n, "non-simple/full-real-degree", bad, "constant<=0", nonposconst,
          "leading<=0", nonposlead, "common gaps", len(sep), "/", m-1,
          "separators" if n in (9,12) else "", sep if n in (9,12) else "")

for q in (2,3,4,5):
    results = []
    for k in range(27-q*q):
        n = q*q+k
        if n < 5:
            continue
        L = Counter({q:q*(q+1)-1})
        L[q+k] += 1
        f = mixed(n,L)
        s = sturm(gamma(f))
        m = (n-4)//2
        if s != (m,m,0,0):
            print("affine exceptional", q,k, "H*",f, "square-free H* Sturm",sturm(f))
        results.append((k,s))
    print("enlarged affine",q,"k range", (results[0][0],results[-1][0]),
          "last gamma Sturm",results[-1][1])
print("q=3 k=2 H* square-free Sturm", sturm(mixed(11,{3:11,5:1})))
```
