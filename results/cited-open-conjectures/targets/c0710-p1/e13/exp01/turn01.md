```python
from math import gcd, isqrt, prod
from itertools import combinations
from collections import Counter
from sympy import primerange
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def roots(q, a, indices):
    out = []
    for i in indices:
        n = a + q*i
        if n >= 0:
            r = isqrt(n)
            if r*r == n:
                out.append((i, r))
    return out

hist = Counter()
best = []
for q in range(1, 169):
    for w in range((69*q - 169)//26 + 1):
        if gcd(w, q) != 1:
            continue
        hits = roots(q, w*w, range(70))
        hist[len(hits)] += 1
        if len(hits) >= 13:
            best.append((q, w, hits))
print("small-q pairs, histogram, all >=13:", sum(hist.values()), sorted(hist.items()), best)
print("benchmark:", roots(24, 1, range(70)))

# For a row b+h*j, the square part removed from gcd(a+bq,hq)
# divides h because gcd(a,q)=1. The normalized step is thus >=q.
# Table 2's exceptions at lengths 11 and 12 are NOT used.
bounds = [(4,3), (10,4), (15,5), (22,6), (26,7),
          (35,8), (40,9), (51,10), (52,11)]
windows = {()}
for L,k in bounds:
    for h in range(1, 69//k + 1):
        for b in range(h):
            row = tuple(range(b,70,h))
            t = min(L,len(row))
            if t > k:
                for s in range(len(row)-t+1):
                    windows.add((row[s:s+t],k))
windows.remove(())

def affine_copies(pattern):
    v = sorted(pattern)
    g = gcd(*(x-v[0] for x in v))
    v = tuple((x-v[0])//g for x in v)
    d = v[-1]
    return {tuple(sorted(b+h*x for x in u))
            for u in (v, tuple(d-x for x in v))
            for h in range(1,69//d+1)
            for b in range(70-h*d)}

# Avoid copies of every explicitly named sextet even if its rank
# certificate is missing. This is a preference for finding a strong
# survivor, NOT a claim that those copies can be pruned in an exhaustion.
named = [(0,1,8,11,19,23), (33,39,48,54,55,56),
         (4,19,39,46,53,55), (0,1,15,38,52,53)]
avoid = set().union(*(affine_copies(p) for p in named))
# Likewise prefer a mask missing the explicit forbidden/fully solved
# small patterns identified individually in the published second paper.
published = [(0,1,2,3),(0,1,3,4),(0,1,4,5),(0,2,3,5),(0,1,5,6),
             (0,1,2,4,7),(0,1,2,5,7),(0,1,3,7,8),(0,1,4,7,8),
             (0,1,2,9,11),(0,13,24,33,49)]
prefer = avoid | set().union(*(affine_copies(p) for p in published))
pool = IDPool(start_from=71)
def select(solver, row, k, equal=False):
    f = CardEnc.equals if equal else CardEnc.atmost
    solver.append_formula(f(lits=[i+1 for i in row],bound=k,vpool=pool,
                            encoding=EncType.seqcounter).clauses)

with Solver(name="cadical195") as sat:
    select(sat, range(70), 14, True)
    for row,k in sorted(windows):
        select(sat,row,k)
    for row in sorted(prefer):
        sat.add_clause([-i-1 for i in row])
    # Choose full span merely to select a witness.
    ok = sat.solve(assumptions=[1,70])
    print("full-span selection feasible:", ok, "distinct density windows:", len(windows))
    if not ok:
        ok = sat.solve()
    assert ok, "No model under the extra selection preferences; this is not an exhaustion."
    model = set(sat.get_model())
    M = tuple(i for i in range(70) if i+1 in model)
A = set(M)
assert len(M)==14 and all(len(A.intersection(row))<=k for row,k in windows)
assert not any(set(row)<=A for row in prefer)
print("surviving mask:", M)
print("consecutive-window maxima:",
      [(L,max(len(A.intersection(range(b,b+L))) for b in range(71-L))) for L,k in bounds])

def translates(I,p):
    qr = {j*j%p for j in range(p)}
    ns = {0} | (set(range(p))-qr)
    return [[t for t in range(p) if all((t+i)%p in C for i in I)] for C in (qr,ns)]
forced = [p for p in primerange(3,252) if not any(translates(M,p))]
print("forced odd primes <=251 and their product:", forced, prod(forced))
S = named[0]
print("sextet mod 13: first pair, full sextet:", translates(S[:2],13), translates(S,13))
print("seven-index example mod 59, sextet alone mod 59:",
      translates((3,)+named[1],59),translates(named[1],59))

# Remark 9 applied in the actual index units. q can be negative;
# orienting a quartet differently must not silently discard a slope.
from fractions import Fraction
slopes = set()
for b,c,d,e in combinations(M,4):
    u,v,z = c-b,d-b,e-b
    a0 = ((u+v-z)**2 - 4*u*v)**2
    q0 = 8*(u+v-z)*(u-v-z)*(u-v+z)
    if q0:
        assert len(roots(q0,a0-b*q0,(b,c,d,e))) == 4
        slopes.add((Fraction(a0,q0)-b, 1 if q0>0 else -1))
# At a fixed intercept/step ratio, a nonzero hit can normalize the
# common square scale. Testing independent quartet realizations is not enough.
def rational_square(z):
    return z>=0 and isqrt(z.numerator)**2==z.numerator and isqrt(z.denominator)**2==z.denominator
def common_hits(x,sgn):
    t = next(i for i in M if sgn*(x+i)>0 and rational_square(Fraction(1)))
    # An arbitrary pivot need not itself have the right square class.
    # Take the best single pivot class, never the union of different classes.
    groups = []
    for t in M:
        if sgn*(x+t)>0:
            groups.append(tuple(i for i in M if rational_square((x+i)/(x+t))))
    return max(groups,key=len)
scores = Counter()
top = None
for x,sgn in sorted(slopes):
    matched = common_hits(x,sgn)
    scores[len(matched)] += 1
    if top is None or len(matched)>len(top[2]):
        top=(x,sgn,matched)
print("distinct oriented quartet slopes, common-mask hit histogram, best:",
      len(slopes),sorted(scores.items()),top)
```

