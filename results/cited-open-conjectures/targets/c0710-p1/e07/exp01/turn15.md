```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction
from math import gcd, isqrt
from collections import Counter

CUT = 1 << 20
S = (0,1,2,7,15,23,24,34,38,45,52,53,55)

def normalize(J):
    t = min(J)
    d = gcd(*(j-t for j in J))
    return t, d, tuple(sorted((j-t)//d for j in J))

def reflect(I):
    return tuple(I[-1]-x for x in reversed(I))

def canon(J):
    I = normalize(J)[2]
    return min(I, reflect(I))

@lru_cache(None)
def primes(n):
    n = abs(n)
    out = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return tuple(out)

@lru_cache(None)
def squarefree_divisors(n):
    ds = [1]
    for p in primes(abs(n)):
        ds += [p*d for d in ds]
    return tuple(ds + [-d for d in ds])

@lru_cache(None)
def charts(p):
    M = 256 if p == 2 else 81 if p == 3 else p*p
    qr = {j*j % M for j in range(M)}
    full = tuple((j**4 % M, j*j % M) for j in range(M))
    nonunits = full[::p]
    return M, qr, full, nonunits

def locally_possible(A, B, d, p):
    # z² = d*m⁴ + A*m²*n² + (B/d)*n⁴ with coprime m,n.
    # Either n is a unit or m is a unit and n is divisible by p.
    M, qr, full, nonunits = charts(p)
    a, b, e = d % M, A % M, (B//d) % M
    return (any((a*u+b*v+e) % M in qr for u,v in full) or
            any((e*u+b*v+a) % M in qr for u,v in nonunits))

def descent_upper(A, B, ps):
    disc = A*A-4*B
    return tuple(d for d in squarefree_divisors(B)
                 if not (d < 0 and (disc < 0 or (A <= 0 and B > 0)))
                 and all(locally_possible(A,B,d,p) for p in ps))

def rank_zero(roots):
    # Classical rational 2-isogeny descent: 2^rank = |im alpha|*|im alpha'|/4.
    for i,e in enumerate(roots):
        j,k = [x for t,x in enumerate(roots) if t != i]
        A, B = 2*e-j-k, (e-j)*(e-k)
        AA, BB = -2*A, A*A-4*B
        ps = tuple(sorted(set(primes(2*B*BB))))
        D = descent_upper(A,B,ps)
        DD = descent_upper(AA,BB,ps)
        assert len(D)*len(DD) >= 4
        if len(D)*len(DD) == 4:
            return i,D,DD
    return None

symzero = {}
for c in range(3,57):
    for a in range(1,(c+1)//2):
        b = c-a
        if gcd(a,b) != 1:
            continue
        cert = rank_zero((0,-a*a,-b*b))
        if cert:
            symzero[(0,a,b,c)] = cert

# Section 4, Corollary 12: the extra-torsion case corresponds only to
# progressions containing zero. Separate it from genuinely empty slope lists.
def sq(n):
    return n >= 0 and isqrt(n)**2 == n

empty4 = {I for I in symzero if not all(sq(j) for j in I)}
zero_only4 = set(symzero)-empty4
prop5 = {(0,1,2,3),(0,1,3,4),(0,1,4,5),(0,2,3,5),(0,1,5,6)}
assert prop5 <= empty4
print("certified symmetric rank-zero, diameter <=51 and <=56:",
      sum(I[-1]<=51 for I in symzero),len(symzero))
print("of these, empty / zero-term only:",len(empty4),sorted(zero_only4))

# Use no failed rank test, sampled slope or unnamed aggregate genus-five
# classification to exclude a pattern. Table 2 is unconditional through N=10;
# section 7 also explicitly gives the empty list for {0,1,2,9,11}.
oriented = {(0,*s) for s in combinations(range(1,19),4) if gcd(*s)==1}
complete = {}
reason = {}
for I in sorted(oriented):
    if any(normalize(J)[2] in empty4 for J in combinations(I,4)):
        complete[I] = ()
        reason[I] = "empty-quartet"
    elif I[-1] <= 9:
        # A positive normalized slope gives five squares in the first ten
        # terms after clearing square denominators and removing a common square.
        complete[I] = tuple(Fraction(q,a) for q,a in ((24,1),(120,1))
                            if all(sq(a+q*j) for j in I))
        reason[I] = "Table 2 at N=10"
    elif canon(I) == canon((0,1,2,9,11)):
        complete[I] = ()
        reason[I] = "explicit section 7"
for I, L in complete.items():
    assert all(r > 0 and r.numerator <= CUT for r in L)
def ncopies(I):
    return sum(57-d*I[-1] for d in range(1,56//I[-1]+1))
print("short normalized patterns oriented / up to reflection:",
      len(oriented),len({canon(I) for I in oriented}))
print("certified positive-slope lists by source:",Counter(reason.values()))
print("nonempty positive lists:",[(I,tuple(map(str,L))) for I,L in complete.items() if L])
print("five-index exclusions (oriented classes / translated-dilated masks):",
      len(complete),sum(map(ncopies,complete)))
print("quartet exclusions (classes / masks):",len(symzero),sum(map(ncopies,symzero)))

Qs = [normalize(J)[2] for J in combinations(S,4)]
short = [(J,*normalize(J)) for J in combinations(S,5) if normalize(J)[2][-1]<=18]
assert len(S)==13 and S[0]==0 and max(S)<57
assert not set(Qs)&symzero.keys()
assert all(I not in complete for J,t,d,I in short)
print("surviving mask",hex(sum(1<<j for j in S)),S)
print("total quartets / quintuples:",len(Qs),sum(1 for _ in combinations(S,5)))
for J,t,d,I in short:
    print("short copy",J,"=",t,"+",d,"*",I,"reflection class",canon(I))
bench = [j for j in range(57) if sq(1+24*j)]
print("benchmark in 57 terms:",len(bench),bench,
      "intersection with mask:",sorted(set(S)&set(bench)))
```
