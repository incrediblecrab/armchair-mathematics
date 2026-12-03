```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd, lcm
from time import monotonic
from base64 import b85encode
from zlib import compress
from sympy import factorint, primerange

# Runs do not share files. Emit portable bitsets of the actual exclusions,
# not filenames or aggregate counts, for the interior-mask computation.
start = monotonic()
deadline = start + 245
P = tuple(map(int, primerange(3, 108)))

@lru_cache(None)
def factors(n):
    return tuple((int(p), int(k)) for p,k in factorint(abs(n)).items())

@lru_cache(None)
def charts(p,M):
    R = {j*j % M for j in range(M)}
    V = {j*j % M for j in range(0,M,p)}
    return R, tuple((s,s*s % M) for s in R), tuple((s,s*s % M) for s in V)

@lru_cache(120000)
def possible(p,M,e,c,f):
    R,A,B = charts(p,M)
    if e in R or f in R:
        return True
    return (any((e*s2+c*s+f) % M in R for s,s2 in A) or
            any((e+c*s+f*s2) % M in R for s,s2 in B))

@lru_cache(35000)
def image(c,b):
    # Upper bound, truncated at 8. A truncated 8 is used only to
    # abandon this descent, never to certify rank zero.
    disc = c*c-4*b
    assert b and disc
    ps = sorted({p for n in (b,disc) for p,k in factors(n) if p != 2})
    places = [(2,256)] + [(p,p**(3 if p<=7 else 2)) for p in ps]
    ds = [1]
    for p,k in factors(b):
        ds += [p*v for v in ds]
    n = 0
    for v in ds:
        for e in (v,-v):
            f = b//e
            if e<0 and f<0 and (c<=0 or disc<0):
                continue
            if all(possible(p,M,e%M,c%M,f%M) for p,M in places):
                n += 1
                if n == 8:
                    return n
    return n

def canonical(roots):
    a,b,c = sorted(roots)
    b,c = b-a,c-a
    d = 1
    for p,k in factors(gcd(b,c)):
        d *= p**(2*(k//2))
    return b//d,c//d

@lru_cache(None)
def rank_zero(b,c):
    roots = (0,b,c)
    models = []
    for r in roots:
        s,t = (r-v for v in roots if v != r)
        a,B = s+t,s*t
        models.append((len(factors(B))+len(factors(a*a-4*B)),a,B))
    for _,a,B in sorted(models):
        k = image(a,B)
        if k<8 and k*image(-2*a,a*a-4*B)<8:
            # 4*2^rank = |im(alpha)|*|im(alpha')|.
            return True
    return False

@lru_cache(None)
def chars(p):
    sq = {j*j%p for j in range(1,p)}
    return tuple(0 if i==0 else 1 if i in sq else -1 for i in range(p))

@lru_cache(None)
def small_torsion(b,c):
    D = b*c*(b-c)
    n = 0
    for p in P:
        if D%p:
            chi = chars(p)
            order = p+1+sum(chi[x*(x-b)*(x-c)%p] for x in range(p))
            n = gcd(n,order)
            if n in (4,8):
                return True
    return False

@lru_cache(None)
def impossible_three(b,c):
    # On a split cubic, all three x-root differences being squares
    # means the point lies in 2E(Q). If rank=0 and torsion divides 8,
    # full rational 2-torsion implies every double is O or 2-torsion.
    # Neither can have all three differences strictly positive.
    return small_torsion(b,c) and rank_zero(b,c)

def pack(flags):
    out = bytearray((len(flags)+7)//8)
    for i,yes in enumerate(flags):
        if yes:
            out[i//8] |= 1 << (i%8)
    return b85encode(compress(bytes(out),9)).decode()

rects = [(a,D-a) for D in range(3,56) for a in range(1,(D+1)//2)
         if gcd(a,D)==1]
rf = [rank_zero(*canonical((0,-a*a,-b*b))) for a,b in rects]
print("rect order: increasing D=a+b then a, gcd(a,D)=1, 0<a<b; "
      "rank-zero rectangles (Cor.12 excludes positive nonzero hits):",
      len(rects),sum(rf),pack(rf),flush=True)

# Reconstruct the previously reported equal-sum-pair sieve rather than
# guessing the identities of the 2,201 shapes from their count.
# Normalize each sextet as {0,i,j,D-j,D-i,D}, gcd(D,i,j)=1.
shapes = [(D,i,j) for D in range(3,56)
          for i,j in combinations(range(1,(D+1)//2),2) if gcd(D,i,j)==1]
flags = [False]*len(shapes)
why = Counter()
for phase in ("reusable triples","direct triple","reciprocal triple"):
    tested = 0
    for k,(D,i,j) in enumerate(shapes):
        if flags[k]:
            continue
        if monotonic()>deadline:
            break
        a,b,c = D-2*j,D-2*i,D
        # w=(2*x+D)^2; w and w-a²,w-b²,w-c² must all be squares.
        # All are strictly positive in a zero-free winning progression.
        if phase=="reusable triples":
            curves = [(0,r*r,s*s) for r,s in combinations((a,b,c),2)]
        elif phase=="direct triple":
            curves = [(a*a,b*b,c*c)]
        else:
            L = lcm(a,b,c)
            # W=-L²/w, W+(L/r)²=(L/r)²*(w-r²)/w, also a square.
            curves = [tuple(-(L//r)**2 for r in (a,b,c))]
        tested += 1
        if any(impossible_three(*canonical(roots)) for roots in curves):
            flags[k] = True
            why[phase] += 1
    print(phase,"tested",tested,"new exclusions",why[phase],
          "cumulative",sum(flags),"elapsed",round(monotonic()-start,1),flush=True)

print("sextet order: increasing D then lexicographic i,j, "
      "0<i<j<D/2, gcd(D,i,j)=1; zero bits mean not excluded:",
      len(shapes),sum(flags),pack(flags),flush=True)
print("named sextet {0,1,15,38,52,53} recovered:",
      flags[shapes.index((53,1,15))])
```
