```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, gcd, isqrt, prod
from sympy import Poly, factorint, primerange, symbols

# Replace sampling by an exhaustive mask class: six pairs with the same
# index sum in a 57-term window. A reflection-symmetric 13-hit mask is
# a special case, with a square also at the integer center.
def insert(B,x):
    while x:
        j = x.bit_length()-1
        if j not in B:
            B[j] = x
            return
        x ^= B[j]

@lru_cache(maxsize=200000)
def loc(x,p):
    assert x
    if not p: return int(x<0)
    v = 0
    while x%p==0:
        x//=p
        v^=1
    if p==2:
        return v | ((((x-1)//2)&1)<<1) | ((((x*x-1)//8)&1)<<2)
    return v | (int(pow(x%p,(p-1)//2,p)!=1)<<1)

def hil(a,b,p):
    if not p: return a&b
    u,v = a&1,b&1
    if p==2: return ((a>>1)&(b>>1)&1) ^ (u*(b>>2)) ^ (v*(a>>2))
    return (u*v*((p-1)//2) ^ u*(b>>1) ^ v*(a>>1))&1

@lru_cache(None)
def supp(x): return tuple(map(int,factorint(x)))

@lru_cache(None)
def bound(e):
    dif = [v-u for u,v in combinations(e,2)]
    S = sorted({2}.union(*(supp(d) for d in dif)))
    G,rows = [-1]+S,{}
    for p in [0]+S:
        L = 1 if not p else 3 if p==2 else 2
        B = {}
        for r in e:
            a = [r-u for u in e]
            a[a.index(0)] = prod(v for v in a if v)
            insert(B,loc(a[0],p) | loc(a[1],p)<<L)
        if p and len(B)<L:
            for j in range(-2,20):
                if len(B)==L: break
                den,step = p**max(-j,0),p**max(j,0)
                for r in e:
                    if len(B)==L: break
                    for u in range(1,17 if p==2 else 2*p):
                        if not u%p: continue
                        a = [den*(r-z)+u*step for z in e]
                        if 0 in a: continue
                        b,c,d = (loc(n,p)^loc(den,p) for n in a)
                        if b^c^d: continue
                        insert(B,b | c<<L)
                        if len(B)==L: break
        for w in B.values():
            b,c = w%(1<<L),w>>L
            insert(rows,sum(hil(loc(g,p),s,p)<<(j*len(G)+i)
                            for j,s in enumerate((c,b)) for i,g in enumerate(G)))
    ans = 2*len(G)-len(rows)-2
    assert ans>=0
    return ans

def sqrtq(q):
    q = F(q)
    if q<0: return None
    a,b = isqrt(q.numerator),isqrt(q.denominator)
    return F(a,b) if a*a==q.numerator and b*b==q.denominator else None

X = symbols("X")
def roots(poly):
    return {F(int(t.p),int(t.q)) for t in Poly(poly,X,domain="QQ").ground_roots()}

@lru_cache(None)
def torsion_x(e):
    f = lambda x: prod(x-u for u in e)
    g = 0
    for p in primerange(3,81):
        if len({u%p for u in e})<3: continue
        sq = {y*y%p for y in range(1,p)}
        n = 1+sum(1 if not f(x)%p else 2*int(f(x)%p in sq) for x in range(p))
        g = gcd(g,n)
        if g==4: return set(map(F,e))
    a,b,c = -sum(e),sum(u*v for u,v in combinations(e,2)),-prod(e)
    D = 4*(X**3+a*X**2+b*X+c)
    N = X**4-2*b*X**2-8*c*X+b*b-4*a*c
    three = {x for x in roots(3*X**4+4*a*X**3+6*b*X**2+12*c*X+4*a*c-b*b)
             if sqrtq(f(x)) is not None}
    allx = set(map(F,e)) | three
    layer = set(allx)
    for _ in range(2):
        halves = {x for v in layer for x in roots(N-v*D)
                  if f(x) and sqrtq(f(x)) is not None}
        layer = halves-allx
        allx |= halves
    return allx

@lru_cache(None)
def six_slopes(d):
    # In doubled-center coordinates all six square terms are proportional
    # to z +/- d_j. Return every possible z, or None for unresolved.
    e = tuple(x*x for x in d)
    P = prod(e)
    if bound(e)==0:
        candidates = torsion_x(e)
    else:
        e2 = tuple(sorted(-P//a for a in e))
        if bound(e2): return None
        candidates = {-P/x for x in torsion_x(e2) if x}
    zs = set()
    for z2 in candidates:
        z = sqrtq(z2)
        if z is None or sqrtq(prod(z2-a for a in e)) is None: continue
        for q in (z,-z):
            terms = [q+s*k for k in d for s in (-1,1)]
            if 0 not in terms and all(sqrtq(t/terms[0]) is not None for t in terms):
                zs.add(q)
    return tuple(sorted(zs))

def primitive_span(d):
    m = d[-1]
    s = sorted(m+sgn*x for x in d for sgn in (-1,1))
    return s[-1]//gcd(*s)

def triples_blocked(ds,cap):
    blocked,solved,feasible = set(),set(),{}
    for d in combinations(ds,3):
        h = gcd(*d)
        k = tuple(x//h for x in d)
        if primitive_span(k)>cap: continue
        z = six_slopes(k)
        if z is None: continue
        solved.add(k)
        if not z: blocked.add(d)
        else: feasible[k]=z
    return blocked,solved,feasible

span = {4:4,5:7,6:12,7:15,8:22,9:26,10:35,11:40,12:51}
def short_ok(xs):
    if any(xs[j+k-1]-xs[j]<w for k,w in span.items() for j in range(len(xs)-k+1)):
        return False
    m = sum(1<<x for x in xs)
    if any(m & (m>>h) & (m>>(2*h)) & (m>>(3*h)) for h in range(1,xs[-1]//3+1)):
        return False
    return not (m & (m>>2) & (m>>13) & (m>>22) & (m>>33) & (m>>35))

def indices(D,with_center):
    m = D[-1]
    xs = [(m+s*d)//2 for d in D for s in (-1,1)]
    if with_center: xs.append(m//2)
    return tuple(sorted(xs))

for ds in (tuple(range(2,57,2)),tuple(range(1,56,2))):
    integer_center = not ds[0]%2
    print("\ncenter", "integer" if integer_center else "half-integer",
          "six-pair normalized windows",comb(len(ds),6),flush=True)
    alive = None
    for cap in (28,56):
        blocked,solved,feasible = triples_blocked(ds,cap)
        source = combinations(ds,6) if alive is None else alive
        alive = [D for D in source if not any(t in blocked for t in combinations(D,3))]
        sub = [D for D in alive if short_ok(indices(D,False))]
        print("primitive sextet span cap",cap,"solved primitive radius triples",len(solved),
              "actual six-hit slopes",{k:tuple(map(str,v)) for k,v in feasible.items()},
              "blocked raw triples",len(blocked),"six-pair sets left",len(alive),
              "also meeting short-window constraints",len(sub),flush=True)
        if integer_center:
            centered = [D for D in sub if short_ok(indices(D,True))]
            print("  unresolved reflection-symmetric 13-hit masks",len(centered),
                  "first examples",[indices(D,True) for D in centered[:4]],flush=True)
    print("first unresolved 12-hit sets with six equal-sum pairs",
          [indices(D,False) for D in sub[:4]],flush=True)
```
