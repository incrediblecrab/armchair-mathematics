```python
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations_with_replacement, product
from math import comb, gcd, lcm
from random import Random
from time import monotonic
import sympy as sp

start = monotonic()
t = sp.Symbol("t")

@lru_cache(None)
def tables(r):
    top = (1 << r) - 1
    targets = []
    for J in range(top, 0, -1):
        groups = [[] for _ in range(J.bit_count() + 1)]
        I = J
        while I:
            I = (I - 1) & J
            diff = J ^ I
            kids = []
            while diff:
                b = diff & -diff
                kids.append(I | b)
                diff ^= b
            groups[len(kids)].append((I, tuple(kids)))
        targets.append((J, groups))
    # Gamma polynomial of 1+x+...+x^k, relative to degree k.
    q = [tuple((-1)**j * comb(k-j, j) for j in range(k//2+1))
         for k in range(r+1)]
    return targets, q

def local(s):
    top = len(s)-1
    r = top.bit_count()
    L = lcm(*range(1, s[top]-s[0]+1))
    multiplier = [0] + [L//j for j in range(1, s[top]-s[0]+1)]
    # h[I] carries scale L^(r-|I|); v[I] carries L^(|J|-|I|).
    h = [[0]*((r-I.bit_count()+1)//2) for I in range(top+1)]
    v = [0]*(top+1)
    get = v.__getitem__
    targets, q = tables(r)
    for J, groups in targets:
        v[J] = 1
        for e in range(1, len(groups)):
            sign = (-1)**(e+1)
            if J == top:
                # The last gap contributes B_e-A_e.
                p = [sign*z for z in q[e-1]]
            else:
                p = [0]*(len(q[e])+len(h[J])-1)
                for a, z in enumerate(q[e]):
                    for b, w in enumerate(h[J]):
                        p[a+b] += sign*z*w
            for I, kids in groups[e]:
                w = multiplier[s[J]-s[I]] * sum(map(get, kids))
                v[I] = w
                a = h[I]
                for k, z in enumerate(p):
                    a[k] += w*z
    return h[0], L**r

def matching_ranks(supports):
    # A row mask is reachable iff every selected row can be matched.
    reach = [None]*(1 << len(supports))
    reach[0] = {0}
    ranks = [0]*len(reach)
    for S in range(1, len(reach)):
        b = S & -S
        prev = reach[S ^ b]
        a = prev.copy()
        supp = supports[b.bit_length()-1]
        for rows in prev:
            avail = supp & ~rows
            while avail:
                i = avail & -avail
                a.add(rows | i)
                avail ^= i
        reach[S] = a
        ranks[S] = max(map(int.bit_count, a))
    return ranks

def check_full(supports):
    ranks = matching_ranks(supports)
    E = len(ranks)-1
    r = ranks[E]
    cl = []
    for S in range(E+1):
        F = S
        for i in range(len(supports)):
            if ranks[S | (1 << i)] == ranks[S]:
                F |= 1 << i
        cl.append(F)
    flats = sorted(set(cl))
    # Independent reference: mu, then the signed reversed characteristic
    # kernel divided by x-1, then triangular incidence inversion.
    mu = {}
    H = {E:[1]}
    for F in reversed(flats[:-1]):
        above = [J for J in flats if F & J == F]
        mu[F,F] = 1
        h = [0]*(r-ranks[F])
        for J in above[1:]:
            W = [K for K in above if K & J == K and K != J]
            mu[F,J] = -sum(mu[F,K] for K in W)
            e = ranks[J]-ranks[F]
            kernel = [0]*(e+1)
            for K in W+[J]:
                kernel[ranks[K]-ranks[F]] += (-1)**e * mu[F,K]
            assert sum(kernel) == 0
            c = 0
            for i in range(e):
                c -= kernel[i]
                for j, z in enumerate(H[J]):
                    h[i+j] += c*z
        H[F] = h
    total = [Fraction(0)]*((r+1)//2)
    nb = 0
    for D in range(E+1):
        if D.bit_count() != r or ranks[D] != r:
            continue
        nb += 1
        subs = [0]
        for i in range(len(supports)):
            if D >> i & 1:
                subs += [S | (1 << i) for S in subs]
        g, den = local([cl[S].bit_count() for S in subs])
        for k, z in enumerate(g):
            total[k] += Fraction(z, den)
    rebuilt = [0]*r
    for k, z in enumerate(total):
        for j in range(r-2*k):
            rebuilt[k+j] += z*comb(r-1-2*k, j)
    assert rebuilt == H[cl[0]], (total, rebuilt, H[cl[0]])
    print("basis-sum check: supports, bases, flats, full H, full gamma =",
          supports, nb, len(flats), H[cl[0]], list(map(str, total)), flush=True)

check_full([1,2,4,7])
check_full([1,2,4,8,16,7,7,28])

# Point (x,y) has bit 3*x+y. Lines in each direction are indexed by c=0,1,2.
lines = []
for d in range(4):
    for c in range(3):
        lines.append(sum(1 << (3*x+y) for x,y in product(range(3), repeat=2)
                         if (x == c if d == 0 else (y-(d-1)*x)%3 == c)))
inside = [[j for j,L in enumerate(lines) if L & I == L] for I in range(512)]
V = (0,1,3,9)
cases = {}
def add(m, tag):
    cases.setdefault(tuple(m), tag)

# GL(2,3) induces all 24 permutations of the four directions.
for v in combinations_with_replacement(V,4):
    add([m for m in v for _ in range(3)], "constant classes")
for indices in [(0,3), (0,3,6), (0,3,7), (0,3,6,9), (0,3,7,10)]:
    for weights in product(V[1:], repeat=len(indices)):
        m = [0]*12
        for i,w in zip(indices,weights):
            m[i] = w
        add(m,"intersecting lines")

rng = Random(730903)
for i in range(384):
    if i % 3 == 0:
        m = [rng.choice(V) for _ in range(12)]
    elif i % 3 == 1:
        m = [rng.choice((0,9)) for _ in range(12)]
    else:
        m = [w for w in rng.choices(V,k=4) for _ in range(3)]
        for j in rng.sample(range(12),rng.randrange(1,7)):
            m[j] = rng.choice(V)
    add(m,"unequal stress")

records = []
bad = []
examples = {tuple([0]*12), (9,0,0,3,0,0,0,1,0,0,9,0)}
eps = sp.Rational(1,2**20)
for m,tag in cases.items():
    s = [I.bit_count()+sum(m[j] for j in js) for I,js in enumerate(inside)]
    g, den = local(s)
    divisor = reduce(gcd, g)
    primitive = [z//divisor for z in g] if divisor else g
    P = sp.Poly.from_list(primitive[::-1], gens=t, domain=sp.ZZ)
    iso = P.intervals(eps=eps) if not P.is_zero else []
    if m in examples:
        print("example m, exact local scale, primitive gamma, isolation =",
              m, Fraction(divisor,den), primitive, iso, flush=True)
    if len(iso) != 4 or any(mult != 1 or ab[1] >= 0 for ab,mult in iso):
        bad.append((m,tag,primitive,iso))
        if len(bad) <= 3:
            print("LOCAL exception (not a matroid certificate):", bad[-1], flush=True)
    else:
        records.append((m,tuple(ab for ab,_ in iso),primitive))
print("line masks:",lines)
print("case counts:",{tag:list(cases.values()).count(tag) for tag in set(cases.values())})
print("four distinct negative local roots:",len(records),"exceptions:",len(bad))
if records:
    bounds = []
    for j in range(4):
        left = min(records,key=lambda a:a[1][j][0])
        right = max(records,key=lambda a:a[1][j][1])
        bounds.append((left[1][j][0],right[1][j][1]))
        print("root",j+1,"outer bounds",bounds[-1],"extremizing patterns",left[0],right[0])
    separators = []
    for j in range(3):
        a,b = bounds[j][1],bounds[j+1][0]
        if a >= b:
            print("no certified gap",j+1,"endpoints",a,b)
            continue
        for d in range(1,100000):
            n = int(sp.floor(a*d))+1
            q = sp.Rational(n,d)
            if q < b:
                separators.append(q)
                break
    print("separators (from -infinity toward 0):",separators)
    if len(separators)==3:
        for _,_,g in records:
            vals = []
            for q in separators:
                n,d = map(int,q.as_numer_denom())
                vals.append(sum(z*n**i*d**(4-i) for i,z in enumerate(g)))
            assert g[4]>0 and vals[0]<0<vals[1] and vals[2]<0<g[0]
        print("alternating exact integer evaluations verified for",len(records),"quartics")
print("seconds:",round(monotonic()-start,2))
```
