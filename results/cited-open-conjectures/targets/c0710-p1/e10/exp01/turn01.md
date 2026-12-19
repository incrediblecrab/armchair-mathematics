```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict, Counter
from functools import lru_cache
from fractions import Fraction as F
from math import gcd, isqrt
from sympy import factorint
import gzip, json, os, tempfile

N = 56
def square(n):
    return n >= 0 and isqrt(n)**2 == n

def mask(S):
    return sum(1 << i for i in S)

def norm(S):
    S = sorted(S)
    m = S[0]
    g = gcd(*(i-m for i in S))
    return tuple((i-m)//g for i in S), m, g

def rev(S):
    return tuple(S[-1]-s for s in reversed(S))

def fits(X, S):
    # S contains 0. Scaling the progression by a common square is immaterial.
    p, d = X.numerator, X.denominator
    if p == 0:
        return all(square(S[1]*i) for i in S)
    return all(square(p*(p+d*i)) for i in S)

@lru_cache(None)
def primes(n):
    return tuple(map(int, factorint(abs(n))))

@lru_cache(None)
def charts(p, M):
    R = {i*i % M for i in range(M)}
    V = {i*i % M for i in range(0, M, p)}
    return R, [(s, s*s % M) for s in R], [(s, s*s % M) for s in V]

@lru_cache(None)
def locally_possible(p, M, e, c, f):
    R, allsq, psq = charts(p, M)
    return (any((e*s2+c*s+f) % M in R for s,s2 in allsq) or
            any((e+c*s+f*s2) % M in R for s,s2 in psq))

def image_bound(c, b):
    # For y²=x(x²+cx+b), x's square class e must pass
    # w²=e*m⁴+c*m²*n²+(b/e)*n⁴ with coprime m,n.
    ds = [1]
    for p in primes(b):
        ds += [p*k for k in ds]
    places = [(2,256)] + [(p,p**(3 if p <= 7 else 2))
                           for p in primes(2*b*(c*c-4*b)) if p != 2]
    k = 0
    for v in ds:
        for e in (v,-v):
            f = b//e
            if max(e,c,f) < 0:
                continue
            if all(locally_possible(p,M,e%M,c%M,f%M) for p,M in places):
                k += 1
    return k

rect = {}
for A in range(1,28):
    for B in range(A+1,56-A):
        if gcd(A,B) != 1:
            continue
        c,b = A*A+B*B, (A*B)**2
        k = image_bound(c,b)
        l = image_bound(-2*c,c*c-4*b)
        assert k*l >= 4
        if k*l == 4:
            D = A+B
            # Rank zero by 2-isogeny descent; torsion slopes by GJ-X Cor. 12.
            rect[(0,A,B,D)] = (F(0),F(-D)) if all(map(square,(A,B,D))) else ()

unknown = [(0,1,2,6,10),(0,3,5,6,10),(0,2,4,5,11),
           (0,2,5,7,11),(0,1,5,8,11),(0,1,6,8,11)]
unknown = set(unknown) | {rev(S) for S in unknown}
short_steps = [(24,1),(120,1),(8,1),(24,25),(120,49),(40,1),(168,1)]
special = (0,13,24,33,49)

@lru_cache(None)
def slopes(S):
    # None means unknown, not empty. Values returned are intercept/step.
    if len(S) == 4:
        return rect.get(S)
    known = None
    if S[-1] <= 11 and S not in unknown:
        known = set()
        for q,a in short_steps:
            for x in (F(a,q), -F(a,q)-S[-1]):
                if fits(x,S):
                    known.add(x)
    if S in (special,rev(special)):
        xs = {F(49,24),F(-49)}
        known = xs if S == special else {-v-S[-1] for v in xs}
    for J in combinations(S,4):
        T,m,g = norm(J)
        if T in rect:
            xs = {g*v-m for v in rect[T] if fits(g*v-m,S)}
            known = xs if known is None else known & xs
    return None if known is None else tuple(sorted(known))

# Construct all 41 boundary masks before arithmetic filters.
blocks = [(0,)+s for k in (2,3) for s in combinations(range(1,5),k)
          if not any(set(range(j,j+4)) <= {0,*s} for j in (0,1))]
boundary = []
for L,R in combinations_with_replacement(blocks,2):
    S = tuple(sorted(set(L) | {55-i for i in R}))
    if all(sum(not (j <= i < j+51) for i in S) >= 3 for j in range(6)):
        boundary.append((L,R,S))
assert len(boundary) == 41

# In the original primitive large-step search, every affine copy of a
# solved short quintet has step too large for its list. In a copy of
# stride d, gcd(a+mq,dq) divides d, so removing its square factor
# cannot decrease the step below q. Zero terms cannot give 13 hits.
log_sextets = [(0,1,15,38,52,53), (0,1,2,51,53,54), (0,1,3,51,52,54)]
log_sextets = set(log_sextets) | {rev(T) for T in log_sextets}
def old_obstruction(S):
    for J in combinations(S,4):
        if norm(J)[0] in rect:
            return "quartet"
    for J in combinations(S,5):
        T = norm(J)[0]
        if (T[-1] <= 11 and T not in unknown) or T in (special,rev(special)):
            return "quintet"
    if any(norm(J)[0] in log_sextets for J in combinations(S,6)):
        return "logged sextet"
    return "survives"

bc = Counter(old_obstruction(S) for L,R,S in boundary)
surv = [(L,R,S) for L,R,S in boundary if old_obstruction(S) == "survives"]
print("benchmark", [i for i in range(N) if square(1+24*i)])
print("rank-zero primitive rectangles of span <=55:",len(rect))
print("boundary filter (additional unnamed log shapes not assumed):",dict(bc))
print("surviving boundary pairs:",[(L,R) for L,R,S in surv])

# Two distinct pairs with the same sum cannot have the same product.
# Otherwise equality determines h uniquely. Store U>0, where u=U/B.
P = [(i,j,i+j,i*j) for i,j in combinations(range(N),2)]
groups = defaultdict(set)
for n,(i,j,s,p) in enumerate(P):
    for k,l,r,v in P[n+1:]:
        B = s-r
        if not B or i in (k,l) or j in (k,l):
            continue
        H = p-v
        if B < 0:
            B,H = -B,-H
        g = gcd(B,H)
        B,H = B//g,H//g
        V = (B*i-H)*(B*j-H)
        if V <= 0 or not square(V):
            continue
        K = (H,B,isqrt(V))
        groups[K].update(((i,j),(k,l)))

triples = []
coverage = Counter()
status = Counter()
pulls = Counter()
wins = set()
samples = {}
def test_x(x,S):
    p,d = x.numerator,x.denominator
    # Both original endpoints must hit. At x=0 a hit at 55 forces
    # the square class of q to be 55.
    a,q = (p*p,p*d) if p else (0,55)
    if not all(square(a+q*i) for i in (*S,0,55)):
        return None
    hits = tuple((i,isqrt(a+q*i)) for i in range(N) if square(a+q*i))
    if len(hits) >= 13:
        wins.add((a,q,hits))
    return len(hits)

for (H,B,U),pairs in groups.items():
    if len(pairs) < 3:
        continue
    for pp in combinations(sorted(pairs),3):
        S = tuple(sorted(i for pair in pp for i in pair))
        assert len(set(S)) == 6
        shifts = [-2*U,2*U]+[B*(i+j)-2*H for i,j in pp]
        T,m,g = norm(shifts)
        assert len(set(T)) == 5
        xs = slopes(T)
        key = min(T,rev(T))
        coverage[key] += 1
        status["unknown" if xs is None else ("empty" if not xs else "finite nonempty")] += 1
        h,u = F(H,B),F(U,B)
        n = test_x(-h,S)
        if n is not None:
            pulls["singular endpoint-compatible",n] += 1
        if xs is not None:
            for v in xs:
                t = (g*v-m)/B
                D = t*t-4*u*u
                if not square(D.numerator) or not square(D.denominator):
                    pulls["nonsquare discriminant"] += 1
                    continue
                e = F(isqrt(D.numerator),isqrt(D.denominator))
                for z in {(t+e)/2,(t-e)/2}:
                    assert z and z+u*u/z == t
                    n = test_x(z-h,S)
                    pulls["regular original test",n] += 1
        triples.append((S,pp,H,B,U,T,m,g,
                        None if xs is None else [str(v) for v in xs]))
        samples.setdefault(key,(pp,str(h),str(u)))

print("global shifted-product triples and normalized shapes:",len(triples),len(coverage))
print("complete-list status by triple:",dict(status))
print("pullbacks (None means a required original hit failed):",dict(pulls))
print("most frequent shapes (all sextet copies, before interior filtering):",
      [(k,v,samples[k]) for k,v in coverage.most_common(8)])
print("triples already forced by a surviving boundary:",
      [(L,R,sum(set(row[0]) <= set(S) for row in triples)) for L,R,S in surv])
print("wins:",sorted(wins))

fd,path = tempfile.mkstemp(prefix="shifted_product_56_",suffix=".json.gz",dir=".")
with os.fdopen(fd,"wb") as raw, gzip.open(raw,"wt") as f:
    json.dump(dict(rect=[(s,[str(x) for x in v]) for s,v in rect.items()],
                   boundary=surv, triples=triples),f)
print("generated catalog:",path)
```
