```python
from functools import cache
from itertools import product
from collections import Counter
from math import comb, gcd
import sympy as sp
from sympy.polys.rings import ring

def solver(q):
    @cache
    def gauss(n, j):
        if j == 0 or j == n:
            return 1
        return gauss(n-1, j-1) + q**j * gauss(n-1, j)

    @cache
    def weight(k, a, b, u, v, w):
        return (gauss(k,u)*gauss(a,v)*gauss(b,w)
                * q**((k-u)*(v+w)))

    @cache
    def h(k, a, b, deleted=False):
        n = k+a+b
        if n == 0:
            return (1,)
        out = [0]*n + [(-1)**n]
        for u,v,w in product(range(k+1), range(a+1), range(b+1)):
            d = u+v+w
            if not d or (deleted and not (v or w)):
                continue
            c = (-1 if d % 2 == 0 else 1)*weight(k,a,b,u,v,w)
            for i,z in enumerate(window(k-u,a-v,b-w,d)):
                out[i] = out[i] + c*z
        assert out.pop() == 0 and out == out[::-1]
        return tuple(out)

    @cache
    def window(k,a,b,d):
        # Above any actual nonbottom flat all projected extensions are allowed.
        p = h(k,a,b)
        z = 0
        out = []
        for i in range(len(p)+d):
            if i < len(p):
                z = z + p[i]
            if i > d:
                z = z - p[i-d-1]
            out.append(z)
        return tuple(out)
    return h, weight

def gamma(h):
    p = list(h)
    n = len(p)-1
    g = []
    for j in range(n//2+1):
        c = p[j]
        g.append(c)
        for i in range(n-2*j+1):
            p[i+j] = p[i+j] - c*comb(n-2*j,i)
    assert not any(p)
    return g

# Independent enumeration of spans and direct reduced-dual-kernel inversion.
points = list(range(4,8)) + list(range(8,12))
flats = {frozenset({0})}
for v in points:
    flats |= {X | frozenset(z^v for z in X) for X in flats}
F = sorted(flats, key=len)
def dim(X):
    return len(X).bit_length()-1
def typ(X):
    return (dim(X & {0,1,2,3}), int(any(z&4 for z in X)), int(any(z&8 for z in X)))
h2, w2 = solver(2)
types = {(s,i,j) for s,i,j in product(range(3),range(2),range(2))
         if i or j or s == 0}
assert {typ(X) for X in F} == types
for X in F:
    s,i,j = typ(X)
    assert s+i+j == dim(X)
    above = Counter(typ(Y) for Y in F if X <= Y)
    for S,I,J in types:
        want = w2(2-s,1-i,1-j,S-s,I-i,J-j) if S>=s and I>=i and J>=j else 0
        assert above[S,I,J] == want

direct = {F[-1]:(1,)}
for X in reversed(F[:-1]):
    mu = {X:1}
    out = [0]*(4-dim(X))
    for Y in F:
        if not X < Y:
            continue
        mu[Y] = -sum(c for Z,c in mu.items() if Z < Y)
        d = dim(Y)-dim(X)
        rev = [0]*(d+1)
        for Z,c in mu.items():
            if Z <= Y:
                rev[dim(Z)-dim(X)] += (-1)**d*c
        assert sum(rev) == 0
        c = 0
        for j in range(d):
            c -= rev[j]
            for l,v in enumerate(direct[Y]):
                out[j+l] += c*v
    direct[X] = tuple(out)
assert direct[F[0]] == h2(2,1,1,True)
print("Direct F2 check: flats by rank", sorted(Counter(map(dim,F)).items()),
      "all containment counts agree; H ascending", direct[F[0]], flush=True)

def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p

def primitive(p):
    p = trim(p)
    c = gcd(*p)
    return [v//c for v in p] if c > 1 else p

def sturm(p):
    p = primitive(p)
    chain = [p]
    b = primitive([i*p[i] for i in range(1,len(p))])
    while b:
        chain.append(b)
        r = p
        while len(r) >= len(b):
            shift = len(r)-len(b)
            c = r[-1]*(1 if b[-1] > 0 else -1)
            r = [abs(b[-1])*v for v in r]
            for j,v in enumerate(b):
                r[j+shift] -= c*v
            r = primitive(r)
        p,b = b,[-v for v in r]
    return chain

def variations(values):
    s = [v>0 for v in values if v]
    return sum(a!=b for a,b in zip(s,s[1:]))

def certificate(p):
    p = trim(p)
    seq = sturm(p)
    if len(seq[-1]) > 1:
        f = sp.Poly.from_list(p[::-1], sp.Symbol('x'), domain=sp.ZZ).sqf_part()
        seq = sturm([int(v) for v in reversed(f.all_coeffs())])
    vs = (variations([f[-1]*(-1)**(len(f)-1) for f in seq]),
          variations([f[0] for f in seq]),
          variations([f[-1] for f in seq]))
    return len(seq[0])-1, vs  # square-free degree, variations at -inf, 0, +inf

# Direct symbolic arithmetic in Z[q], not interpolation.
R,Q = ring('q',sp.ZZ)
q = sp.Symbol('q')
hs,_ = solver(Q)
gs = gamma(hs(2,4,4,True))
G = [sp.Poly.from_dict({m:int(c) for m,c in R(f).items()},q,domain=sp.ZZ)
     for f in gs]
for j,f in enumerate(G):
    v = min(m[0] for m in f.monoms())
    print("g", j, "= q^", v, "* polynomial with ascending coefficients",
          [int(f.nth(i)) for i in range(v,f.degree()+1)], flush=True)

e,d,c,b,a = G
I = 12*a*e - 3*b*d + c*c
J = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
disc = (4*I**3-J**2).exquo_ground(27)
for name,f in [('leading',a),('discriminant',disc),('constant',e)]:
    shift = f.shift(2)
    coeff = [int(x) for x in shift.all_coeffs()]
    changes = variations(coeff)
    print(name, "degree", f.degree(), "value at 2", coeff[-1],
          "Descartes variations after q=2+z", changes,
          "minimum shifted coefficient", min(coeff), flush=True)
    if changes or not coeff[-1]:
        print("isolating intervals on [2,infinity):",
              f.intervals(inf=sp.Integer(2), eps=sp.Rational(1,10**6)), flush=True)
    else:
        print("isolating intervals on [2,infinity): []")
sample = h2(2,4,4,True)
assert gamma(sample) == [int(f.eval(2)) for f in G]
print("Seed q=2: H ascending", sample, "G ascending", gamma(sample),
      "G and H square-free Sturm certificates", certificate(gamma(sample)),
      certificate(sample), flush=True)

for Q0 in (2,3,4,8,64):
    hv = h2 if Q0 == 2 else solver(Q0)[0]
    passed = simple = kurtz = 0
    best = None
    distribution = Counter()
    for k in range(2,6):
        for a in range(1,9):
            for b in range(a,9):
                H = hv(k,a,b,True)
                g = trim(gamma(H))
                sf,(vm,v0,vp) = certificate(g)
                n = len(H)-1
                m = len(g)-1
                if g[0] <= 0 or vm-v0 != sf or any(v<0 for v in g):
                    print("Investigate (q,k,a,b)", (Q0,k,a,b), "exact H ascending",
                          H, "G", g, "square-free H certificate", certificate(H), flush=True)
                    continue
                passed += 1
                simple += (sf == m and n-2*m <= 1)
                distribution[n] += 1
                strong = True
                for i in range(1,m):
                    u,v = g[i]**2,g[i-1]*g[i+1]
                    strong &= u > 4*v
                    if v and (best is None or u*best[1] < best[0]*v):
                        best = (u,v,(k,a,b,i))
                kurtz += strong
    u,v,arg = best
    print("q", Q0, "negative-rooted", passed, "/144; simple H", simple,
          "strict Kurtz", kurtz, "degree histogram", sorted(distribution.items()),
          "minimum gamma ratio floor(10^6 * ratio)", 10**6*u//v, "at (k,a,b,i)", arg,
          flush=True)
```

