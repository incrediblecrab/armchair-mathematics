```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from random import Random
from sympy import Poly, factorint, primerange, symbols

# Recover the two exceptional symmetric curves explicitly, and measure the
# union of the proved exclusions on the original sample of distinct masks.
def primitive(I):
    a = min(I)
    g = gcd(*(i-a for i in I))
    return tuple(sorted((i-a)//g for i in I))

def ins(B,x):
    while x:
        k = x.bit_length()-1
        if k not in B:
            B[k] = x
            return
        x ^= B[k]

@lru_cache(maxsize=150000)
def loc(x,p):
    assert x
    if not p: return int(x<0)
    v = 0
    while x%p==0:
        x //= p
        v ^= 1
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

def bound(e):
    dif = [v-u for u,v in combinations(e,2)]
    S = sorted({2}.union(*(supp(d) for d in dif)))
    G = [-1]+S
    rows = {}
    for p in [0]+S:
        L = 1 if not p else 3 if p==2 else 2
        B = {}
        for r in e:
            a = [r-u for u in e]
            a[a.index(0)] = prod(v for v in a if v)
            ins(B,loc(a[0],p) | loc(a[1],p)<<L)
        if p and len(B)<L:
            for k in range(-2,20):
                if len(B)==L: break
                den,step = p**max(-k,0),p**max(k,0)
                for r in e:
                    if len(B)==L: break
                    for u in range(1,17 if p==2 else 2*p):
                        if not u%p: continue
                        a = [den*(r-h)+u*step for h in e]
                        if 0 in a: continue
                        b,c,d = (loc(n,p)^loc(den,p) for n in a)
                        if b^c^d: continue
                        ins(B,b | c<<L)
                        if len(B)==L: break
        for w in B.values():
            # In triple coordinates the third slot is the XOR of the first
            # two; Hilbert orthogonality leaves just the two cross terms.
            b,c = w%2**L,w>>L
            ins(rows,sum(hil(loc(g,p),s,p)<<(j*len(G)+i)
                         for j,s in enumerate((c,b)) for i,g in enumerate(G)))
    return 2*len(G)-len(rows)-2

def sq(q):
    q = F(q)
    if q<0: return None
    a,b = isqrt(q.numerator),isqrt(q.denominator)
    return F(a,b) if a*a==q.numerator and b*b==q.denominator else None

X = symbols("X")
def roots(poly):
    return {F(int(t.p),int(t.q)) for t in Poly(poly,X,domain="QQ").ground_roots()}

def torsion_x(e):
    a,b,c = -sum(e),sum(u*v for u,v in combinations(e,2)),-prod(e)
    f = lambda x: prod(x-u for u in e)
    # First try a short good-reduction certificate for minimal torsion.
    d = 0
    for p in primerange(3,81):
        if len({r%p for r in e})<3: continue
        squares = {y*y%p for y in range(1,p)}
        n = 1+sum(1 if not f(x)%p else 2*int(f(x)%p in squares) for x in range(p))
        d = gcd(d,n)
        if d==4: return set(map(F,e))
    # Full rational two-torsion and Mazur: every point has order dividing
    # 8 or 6. Find all rational 3-torsion abscissae and twice take halves
    # starting at 2- and 3-torsion, retaining only rational ordinates.
    D = 4*(X**3+a*X**2+b*X+c)
    N = X**4-2*b*X**2-8*c*X+b*b-4*a*c
    three = {x for x in roots(3*X**4+4*a*X**3+6*b*X**2+12*c*X+4*a*c-b*b)
             if sq(f(x)) is not None}
    allx = set(map(F,e)) | three
    layer = set(allx)
    for _ in range(2):
        halves = {x for v in layer for x in roots(N-v*D)
                  if f(x) and sq(f(x)) is not None}
        layer = halves-allx
        allx |= halves
    return allx

catalogue = {}
exceptions = {}
shapes = {primitive((0,i,j,c-j,c-i,c)) for c in range(5,29)
          for i,j in combinations(range(1,(c+1)//2),2)}
for I in sorted(shapes):
    c = I[-1]
    d = [c-2*i for i in I[:3]]
    g = gcd(*d)
    e = tuple(sorted((k//g)**2 for k in d))
    P = prod(e)
    if bound(e)==0:
        z2s = torsion_x(e)
    else:
        e2 = tuple(sorted(-P//a for a in e))
        if bound(e2)!=0: continue
        z2s = {-P/x for x in torsion_x(e2) if x}
    ts = set()
    for z2 in z2s:
        z = sq(z2)
        if z is None or sq(prod(z2-a for a in e)) is None: continue
        ts.update(((g*z-c)/2,(-g*z-c)/2))
    assert {-F(i) for i in I} <= ts
    finite = tuple(sorted(ts-{-F(i) for i in I}))
    catalogue[I] = finite
    if finite:
        exceptions[I] = finite
        for t in finite:
            ratios = [(t+i)/t for i in I]
            bad = next((i,r) for i,r in zip(I,ratios) if sq(r) is None)
            print("exception I",I,"t",str(t),"all six ratios",
                  [str(r) for r in ratios],"first nonsquare",bad[0],str(bad[1]))
assert len(catalogue)==308 and sorted(map(len,exceptions.values()))==[2,2]

# A complete rational point list can also be transferred by moving a
# nonbranch rational slope to infinity. This is possible only for the two
# exceptional shapes. Normalize the resulting rational branch positions.
transferred = {}
for I,ts in exceptions.items():
    for s in ts:
        # x=1/(t-s), i.e. x=0 for t=infinity.  The leading coefficient of
        # the transformed sextic is prod(s+i), a nonzero rational square.
        U = [1/(-F(i)-s) for i in I]
        K = lcm(*(x.denominator for x in U))
        u = sorted(int(K*x) for x in U)
        delta = gcd(*(x-u[0] for x in u))
        J = tuple((x-u[0])//delta for x in u)
        # New slope = minus translated/scaled x at a rational point.
        newts = {F(u[0],delta)}
        newts.update((u[0]-K/(t-s))/delta for t in ts if t!=s)
        assert not any(all(sq((t+i)/t) is not None for i in J) for t in newts)
        transferred[J] = newts
        print("projectively transferred I",J,"finite nonbranch slopes",
              sorted(map(str,newts)),"fits 57 terms",J[-1]<=56)

new = [(0,1,6,17,18,27),(0,1,7,14,25,27),
       (0,1,12,16,21,25),(0,2,4,21,25,27)]
span = {2:1,3:2,4:4,5:7,6:12,7:15,8:22,9:26,10:35,11:40,12:51}
rng,seen = Random(260211),set()
while len(seen)<2048:
    end = rng.randrange(52,57)
    xs = (0,*sorted(rng.sample(range(1,end),11)),end)
    if any(xs[j+k-1]-xs[j]<d for k,d in span.items() for j in range(14-k)): continue
    mask = sum(1<<x for x in xs)
    if any(mask & (mask>>d) & (mask>>(2*d)) & (mask>>(3*d)) for d in range(1,end//3+1)): continue
    if mask & (mask>>2) & (mask>>13) & (mask>>22) & (mask>>33) & (mask>>35): continue
    seen.add(min(xs,tuple(end-x for x in reversed(xs))))

def reflect(I): return tuple(I[-1]-x for x in reversed(I))
def embeddings(shapes,cap):
    return {tuple(h*x for x in p) for I in shapes for p in (I,reflect(I))
            for h in range(1,cap//p[-1]+1)}
def contains(mask,pats):
    for p in pats:
        v = mask
        for x in p[1:]:
            v &= mask>>x
            if not v: break
        if v: return True
    return False

masks = {sum(1<<x for x in I) for I in seen}
for cap in (28,56):
    left = {m for m in masks if not contains(m,emb)} if (emb:=embeddings(catalogue,cap)) else set(masks)
    print("span cap",cap,"symmetric union",len(masks)-len(left))
    initial = set(left)
    for I in new:
        emb = embeddings([I],cap)
        matches = {m for m in initial if contains(m,emb)}
        print("  Chabauty I",I,"in symmetric survivors",len(matches),"new in order",len(left&matches))
        left -= matches
    emb = embeddings(transferred,cap)
    extra = {m for m in left if contains(m,emb)}
    left -= extra
    print("  extra projective exclusions",len(extra),"total distinct masks excluded",2048-len(left),
          "still unresolved",len(left))
bench = [n for n in range(57) if isqrt(1+24*n)**2==1+24*n]
print("Q(57;24,1)",len(bench),"indices",bench)
```
