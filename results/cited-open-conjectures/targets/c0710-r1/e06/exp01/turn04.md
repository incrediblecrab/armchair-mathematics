```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from random import Random
from sympy import Poly, ZZ, factorint, primerange, symbols

# Exhaust the symmetric shapes, not just the 21 most frequent in the sample.
# Scaling the index set does not change its normalized genus-two curve.
def shape(p):
    p = tuple(i-p[0] for i in p)
    g = gcd(*p)
    return tuple(i//g for i in p)

def insert(B,v):
    while v:
        k = v.bit_length()-1
        if k not in B:
            B[k] = v
            return
        v ^= B[k]

@lru_cache(maxsize=200000)
def loc(n,p):
    assert n
    v = 0
    while n%p == 0:
        n //= p
        v ^= 1
    return v | (({1:0,3:1,5:2,7:3}[n%8] if p==2 else
                 int(pow(n%p,(p-1)//2,p)!=1))<<1)

@lru_cache(None)
def primes_of(n):
    return tuple(map(int,factorint(n)))

@lru_cache(None)
def rank_bound(e):
    dif = [v-u for u,v in combinations(e,2)]
    S = sorted({2}.union(*(primes_of(d) for d in dif)))
    G = [-1]+S
    rows = {0:1}
    for p in S:
        L = 3 if p==2 else 2
        B = {}
        for j,r in enumerate(e):
            a = [r-u for u in e]
            a[j] = prod(u for u in a if u)
            insert(B,loc(a[0],p) | loc(a[1],p)<<L)
        for k in range(-2,20):
            if len(B)==L: break
            den,step = p**max(-k,0),p**max(k,0)
            for r in e:
                if len(B)==L: break
                for u in range(-max(9,p),max(9,p)+1):
                    if u%p==0: continue
                    a = [den*(r-h)+u*step for h in e]
                    if 0 in a: continue
                    b = [loc(v,p)^loc(den,p) for v in a]
                    if b[0]^b[1]^b[2]: continue
                    insert(B,b[0] | b[1]<<L)
                    if len(B)==L: break
        if len(B)!=L: continue  # skipping only weakens an upper bound
        col = [loc(g,p) for g in G]
        col += [h<<L for h in col]
        for m in range(1,1<<(2*L)):
            if all((m&v).bit_count()%2==0 for v in B.values()):
                insert(rows,sum(((m&v).bit_count()%2)<<j for j,v in enumerate(col)))
    b = 2*len(G)-len(rows)-2
    assert b>=0
    return b

def sq(q):
    q = F(q)
    if q<0: return None
    a,b = isqrt(q.numerator),isqrt(q.denominator)
    return F(a,b) if a*a==q.numerator and b*b==q.denominator else None

X = symbols('X')
def ratroots(poly):
    return [F(int(x.p),int(x.q)) for x in Poly(poly,X,domain=ZZ).ground_roots()]

def torsion_x(e):
    # For full rational two-torsion, Mazur permits Z/2 x Z/(2m), 1<=m<=4.
    # Enumerate its entire 2-primary part by halving rational 2-torsion
    # twice, and its 3-primary part via the 3-division polynomial.
    a,b,c = -sum(e),sum(u*v for u,v in combinations(e,2)),-prod(e)
    f = lambda x: (x-e[0])*(x-e[1])*(x-e[2])
    def plus(U,V):
        if U is None: return V
        if V is None: return U
        x,y = U
        u,v = V
        if x==u and y==-v: return None
        m = (v-y)/(u-x) if x!=u else (3*x*x+2*a*x+b)/(2*y)
        h = m*m-a-x-u
        return h,m*(x-h)-y
    two = {None} | {(F(t),F(0)) for t in e}
    layer = set(two)-{None}
    for _ in range(2):
        new = set()
        for x,y in layer:
            r = [sq(x-t) for t in e]
            if any(s is None for s in r): continue
            for u in {r[0],-r[0]}:
                for v in {r[1],-r[1]}:
                    for w in {r[2],-r[2]}:
                        if u*v*w!=-y: continue
                        h = x+u*v+v*w+w*u
                        k = sq(f(h))
                        if k is None: continue
                        for V in ((h,k),(h,-k)):
                            if plus(V,V)==(x,y): new.add(V)
        layer = new-two
        two |= new
    three = {None}
    for x in ratroots(3*X**4+4*a*X**3+6*b*X**2+12*c*X+4*a*c-b*b):
        y = sq(f(x))
        if y is not None:
            three.update(((x,y),(x,-y)))
    full = {plus(T,U) for T in two for U in three}
    assert len(full) in (4,8,12,16)
    return {T[0] for T in full if T is not None}

def solve(I):
    c = I[-1]
    d = [c-2*i for i in I[:3]]
    g = gcd(*d)
    A = tuple(sorted((i//g)**2 for i in d))
    P = prod(A)
    e2 = tuple(sorted(-P//a for a in A))
    bounds = rank_bound(A),rank_bound(e2)
    if min(bounds)>0: return bounds,None
    possible = None
    if bounds[0]==0:
        possible = torsion_x(A)
    if bounds[1]==0:
        from2 = {-P/x for x in torsion_x(e2) if x}
        possible = from2 if possible is None else possible & from2
    # z=0 has w²=-P<0. Both points at infinity have no finite slope.
    roots = set()
    for z2 in possible:
        z = sq(z2)
        if z is None or sq(prod(z2-a for a in A)) is None: continue
        roots.update((F(g*z-c,2),F(-g*z-c,2)))
    assert {-F(i) for i in I} <= roots
    return bounds,tuple(sorted(roots-{-F(i) for i in I}))

universe = sorted({shape((0,i,j,c-j,c-i,c)) for c in range(5,29)
                   for i,j in combinations(range(1,(c+1)//2),2)})
catalogue = {}
bounds_hist = Counter()
for I in universe:
    bounds,slopes = solve(I)
    bounds_hist[bounds] += 1
    if slopes is not None: catalogue[I] = slopes
print("primitive symmetric sextets span <=28",len(universe),"quotient rank upper bounds",sorted(bounds_hist.items()))
print("complete genus-two lists",len(catalogue),"nonbranch slope counts",sorted(Counter(map(len,catalogue.values())).items()))

bench = tuple(n for n in range(57) if sq(1+24*n) is not None)
certified = set()
wins = set()
extendible = {}
for I,slopes in catalogue.items():
    realisable = [t for t in slopes if all(sq((t+i)/t) is not None for i in I)]
    m = 0
    for t in realisable:
        for h in range(1,56//I[-1]+1):
            # Reflection is already accounted for by t -> -c-t.
            for b in range(57-h*I[-1]):
                q = 1/(h*t)
                a = 1-b*q
                hits = tuple(n for n in range(57) if sq(a+n*q) is not None)
                assert all(b+h*i in hits for i in I)
                m = max(m,len(hits))
                if len(hits)>len(bench):
                    K = lcm(a.denominator,q.denominator)
                    wins.add((57,int(q*K*K),int(a*K*K),hits))
    if m: extendible[I]=(realisable,m)
    if m<=len(bench): certified.add(I)
print("six-hit slopes and maximum after all 57-window embeddings:",
      [(I,tuple(map(str,ts)),m) for I,(ts,m) in extendible.items()])
print("certified exclusions for a WIN",len(certified),"explicit wins",sorted(wins))

# Rebuild exactly the original mask sample; count unions rather than adding
# incidence counts. Also prioritize nonsymmetric survivors for full J descent.
span = {2:1,3:2,4:4,5:7,6:12,7:15,8:22,9:26,10:35,11:40,12:51}
rng,seen = Random(260211),set()
while len(seen)<2048:
    end=rng.randrange(52,57)
    xs=(0,*sorted(rng.sample(range(1,end),11)),end)
    if any(xs[j+k-1]-xs[j]<d for k,d in span.items() for j in range(14-k)): continue
    mask=sum(1<<x for x in xs)
    if any(mask & (mask>>d) & (mask>>(2*d)) & (mask>>(3*d)) for d in range(1,end//3+1)): continue
    if mask & (mask>>2) & (mask>>13) & (mask>>22) & (mask>>33) & (mask>>35): continue
    seen.add(min(xs,tuple(end-x for x in reversed(xs))))
cov=Counter()
queue=Counter()
for xs in seen:
    short,long=False,False
    patterns=set()
    for s in combinations(xs,6):
        w=s[-1]-s[0]
        if all(s[j]+s[5-j]==s[0]+s[-1] for j in (1,2)):
            if shape(s) in certified:
                long=True
                if w<=28: short=True
        elif w<=28:
            k=shape(s)
            patterns.add(min(k,tuple(k[-1]-i for i in reversed(k))))
    cov[short,long]+=1
    if not long: queue.update(patterns)
print("sample masks (covered at span<=28, covered allowing dilations to span<=56):",sorted(cov.items()))
print("highest recurring nonsymmetric genus-two targets on uncovered masks:",
      sorted(queue.items(),key=lambda kv:(-kv[1],kv[0]))[:20])
```
