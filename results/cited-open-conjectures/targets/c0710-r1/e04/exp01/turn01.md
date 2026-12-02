```python
from math import gcd, isqrt, lcm, prod
from fractions import Fraction as F
from collections import Counter
from itertools import product, combinations
from functools import lru_cache, reduce
from hashlib import sha256
from threading import Timer
from sympy import factorint
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

N = 57
shapes = [(h,k) for k in range(2,N) for h in range(1,k)
          if h+k < N and gcd(h,k) == 1]

# Normalize the square at the first quadruple index to 1. For slope t,
# X=hk+hk(h+k)t gives E: Y^2=X(X+h^2)(X+k^2).
# Compute a full-2-descent rank upper bound, not a bounded point-search bound.
@lru_cache(None)
def prime_factors(n):
    return tuple(map(int, factorint(n)))

def local_code(n,p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v ^= 1
    u = ((n % 8)//2 if p == 2 else int(pow(n % p,(p-1)//2,p) != 1))
    return v | (u << 1)

def paircode(a,b,p):
    return local_code(a,p) | (local_code(b,p) << 3)

def local_image(h,k,p):
    # Generate a subgroup using actual Q_p points. It is the entire local
    # image only when it reaches |E(Q_p)/2E(Q_p)| = 4 (odd p) or 8 (p=2).
    G = {0}
    target = 8 if p == 2 else 4
    def add(n,den2):
        a = [n,n+den2*h*h,n+den2*k*k]
        if 0 in a:
            j = a.index(0)
            a[j] = a[(j+1)%3]*a[(j+2)%3]
        c = [local_code(z,p) for z in a]
        if c[0]^c[1]^c[2] == 0:
            s = c[0] | (c[1]<<3)
            if s not in G:
                G.update(tuple(x^s for x in G))
        return len(G) == target
    roots = (0,-h*h,-k*k)
    for r in roots:
        if add(r,1):
            return G
    if p == 2:
        for u in range(1,32,2):
            if add(u,4):
                return G
    units = range(1,16,2) if p == 2 else range(1,p)
    power = 1
    while power <= 32*p*p*k*k:
        for r in roots:
            for u in units:
                if add(r+power*u,1):
                    return G
        power *= p
    return None  # Dropping an incomplete local test is safe for an upper bound.

omitted = Counter()
def descent(h,k):
    # At any prime at most two roots collide, since gcd(h,k)=1.
    # Odd valuations in the Kummer triple can occur only in that pair.
    candidates = [(1,1),(-1,-1)]
    groups = [prime_factors(h),prime_factors(k),prime_factors(k*k-h*h)]
    for j,ps in enumerate(groups):
        for p in ps:
            candidates += [(a*(p if j!=2 else 1), b*(p if j!=1 else 1))
                           for a,b in candidates]
    for p in sorted(set().union(*groups)):
        G = local_image(h,k,p)
        if G is None:
            omitted[p] += 1
        else:
            candidates = [(a,b) for a,b in candidates if paircode(a,b,p) in G]
    size = len(candidates)
    assert size >= 4 and size & (size-1) == 0
    return size

def square(n):
    return n >= 0 and isqrt(n)**2 == n

def torsion_x(h,k):
    # Mazur: full rational 2-torsion and the order-4 point at X=hk
    # give only (2,4) or (2,8). The order-4 X coordinates are +-hk.
    # A rational half requires X, X+h^2, X+k^2 all squares.
    xs = {0,-h*h,-k*k,h*k,-h*k}
    v = [h*k,h*(h+k),k*(h+k)]
    if all(map(square,v)):
        a,b,c = map(isqrt,v)
        for e,f in product((1,-1),repeat=2):
            xs.add(h*k+e*a*b+f*a*c+e*f*b*c)
    return xs

def rational_square(z):
    return square(z.numerator) and square(z.denominator)

def copies(h,k):
    for d in range(1,57//(h+k)+1):
        for u in range(N-d*(h+k)):
            yield u,d,(u,u+d*h,u+d*k,u+d*(h+k))

def infinite_witness(h,k):
    # A point whose X coordinate is outside the complete torsion list.
    tors = torsion_x(h,k)
    for b in (1,2,3,4,5):
        b2 = b*b
        for a in range(max(-k*k*b2+1,-8000),3001):
            if gcd(a,b)!=1 or (b==1 and a in tors):
                continue
            y2 = a*(a+b2*h*h)*(a+b2*k*k)
            if square(y2):
                return (a,b,isqrt(y2))  # (X,Y)=(a/b^2, c/b^3)

upper = {s:descent(*s) for s in shapes}
rank0 = {s for s in shapes if upper[s]==4}
print("primitive shapes:",len(shapes),"2-descent upper sizes:",sorted(Counter(upper.values()).items()),
      "omitted local tests:",dict(omitted),flush=True)

forbidden = set()
scans = Counter()
special = []
wins = []
for h,k in sorted(rank0):
    rays = set()
    for x in torsion_x(h,k):
        t = F(x-h*k,h*k*(h+k))
        if t>0 and all(rational_square(1+j*t) for j in (h,k,h+k)):
            rays.add((F(1),t))
    # First square zero is missing from the normalization above. In this
    # case coprimality forces h,k,h+k to be squares and the step a square
    # up to dilation. Reversal globally handles negative common differences.
    if all(map(square,(h,k,h+k))):
        rays.add((F(0),F(1)))
    if rays:
        special.append(((h,k),sorted(rays)))
    for u,d,quad in copies(h,k):
        safe = True
        for base,t in rays:
            terms = [base+F(i-u,d)*t for i in range(N)]
            idx = [i for i,z in enumerate(terms) if rational_square(z)]
            assert set(quad)<=set(idx)
            scans[len(idx)] += 1
            if len(idx)>=13:
                roots = [F(isqrt(terms[i].numerator),isqrt(terms[i].denominator)) for i in idx]
                D = lcm(*(r.denominator for r in roots))
                rr = [int(D*r) for r in roots]
                G = reduce(gcd,(r*r-rr[0]**2 for r in rr[1:]))
                S = (rr[-1]**2-rr[0]**2)//G
                assert S<57
                wins.append((h,k,u,d,rr,G,S))
                safe = False
        if safe:
            forbidden.add(quad)

benchmark = [i for i in range(N) if square(1+24*i)]
print("benchmark indices:",benchmark,"next term:",1+24*N)
print("rank-zero shapes:",len(rank0),"forbidden copies:",len(forbidden),
      "nonconstant shape/rays:",special,"window count histogram:",sorted(scans.items()),
      "wins:",wins,flush=True)

cards = CardEnc.atleast(lits=list(range(1,58)),bound=13,encoding=EncType.totalizer).clauses
def solve(edges,seconds):
    clauses = cards + [[1]] + [[-1-i for i in e] for e in sorted(edges)]
    # Anchoring 0 is WLOG by translating the selected indices left.
    with Glucose4(bootstrap_with=clauses,with_proof=True) as solver:
        clock = Timer(seconds,solver.interrupt)
        clock.start()
        try:
            ans = solver.solve_limited(expect_interrupt=True)
        finally:
            clock.cancel()
        if ans is True:
            mask = sorted(v-1 for v in solver.get_model() if 1<=v<=57)[:13]
            assert len(mask)==13 and all(not set(e)<=set(mask) for e in edges)
            return "SAT",mask
        if ans is False:
            proof = solver.get_proof()
            return "UNSAT",(len(proof),sha256("\n".join(proof).encode()).hexdigest())
        return "TIMEOUT",None

def quads_in(mask):
    result = []
    for a,b,c,d in combinations(mask,4):
        if a+d==b+c:
            g = gcd(b-a,c-a)
            result.append(((a,b,c,d),((b-a)//g,(c-a)//g)))
    return result

status,mask = solve(forbidden,35)
print("rank-zero-copy SAT:",status,mask,flush=True)
if status=="SAT":
    print("surviving mask's symmetric quadruples and shapes:",quads_in(mask),flush=True)
    # Stronger diagnostic: can a mask avoid even every shape not already
    # PROVED positive rank? A witness then survives all possible rank-zero
    # improvements, not merely this particular descent calculation.
    positive = {}
    for s in sorted(set(shapes)-rank0):
        w = infinite_witness(*s)
        if w is not None:
            positive[s] = w
    unproved = set(shapes)-rank0-positive.keys()
    print("proved positive rank:",len(positive),"unclassified:",len(unproved),flush=True)
    edges = {quad for h,k in set(shapes)-positive.keys() for _,_,quad in copies(h,k)}
    status2,mask2 = solve(edges,45)
    print("positive-rank-only mask SAT:",status2,mask2,flush=True)
    if status2=="SAT":
        qs = quads_in(mask2)
        print("all symmetric quadruples:",qs)
        print("infinite-order certificates (h,k):(a,b,c), X=a/b², Y=c/b³:",
              [(s,positive[s]) for s in sorted(set(s for _,s in qs))])
```
