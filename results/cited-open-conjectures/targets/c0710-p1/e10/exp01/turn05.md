```python
from itertools import combinations, permutations, product
from fractions import Fraction as F
from collections import Counter
from math import gcd, isqrt
from sympy import factorint, primerange

T = (0,1,49,51,65)
def sq(n):
    return n >= 0 and isqrt(n)**2 == n
def sf(n):
    if not n:
        return 0
    d = -1 if n < 0 else 1
    for p,e in factorint(abs(n)).items():
        if e%2:
            d *= int(p)
    return d

# Enumerate the actual four masks and their orientations, independently
# of the choice of representative for the induced quintet.
hexes = """b0810260002113 b0060048220113 b1000a60020113 b10402a0020113 b1008024880113 b0404260080113 b040c220080113 b020c200081413 b1020260004413 b0210080821813 b0204021801813 b10020e0100813 b0210004823013 b0204021803013 b0844081003013 b0201084881013 b00408a4081013 b0240884081013 b0404260081013 b040c220081013 b1004025082013"""
for hx in hexes.split():
    S = tuple(i for i in range(56) if int(hx,16)>>i&1)
    pairs = list(combinations(S,2))
    groups = {}
    for (i,j),(k,l) in combinations(pairs,2):
        if len({i,j,k,l}) != 4 or i+j == k+l:
            continue
        h = F(i*j-k*l,i+j-k-l)
        v = (i-h)*(j-h)
        if v>0 and sq(v.numerator) and sq(v.denominator):
            u = F(isqrt(v.numerator),isqrt(v.denominator))
            groups.setdefault((h,u),set()).update(((i,j),(k,l)))
    for (h,u),P in groups.items():
        for pp in combinations(sorted(P),3):
            U = sorted([-2*u,2*u]+[i+j-2*h for i,j in pp])
            print("mask",hx,S,"h,u",h,u,"pairs",pp,"induced shifts",list(map(str,U)))

# In T, write s=Y49/Y1. Then up to the common factor Y1²,
# the other squared coordinates are (49-s²)/48, (25s²-1)/24,
# and (4s²-1)/3. Y1=0 would give opposite signs at indices 0 and 49.
# For s=M/N>=0 in lowest terms, 1/2 <= s <= 7. Check both endpoints.
for s in (F(1,2),F(7)):
    v = [(49-s*s)/48,(25*s*s-1)/24,(4*s*s-1)/3]
    print("endpoint",s,"three ratios",list(map(str,v)),
          "valid",all(sq(x.numerator) and sq(x.denominator) for x in v))

# Away from the two endpoints, the six linear factors are positive.
# Each paired product has square class 3,6,3 respectively. Since M,N
# are coprime the paired gcds divide 14,10,4 respectively.
forms = ((-1,7),(1,7),(5,-1),(5,1),(2,-1),(2,1))
twists = [(a,sf(3*a),b,sf(6*b),c,sf(3*c))
          for a,b,c in product((1,2,3,6,7,14,21,42),
                              (1,2,3,5,6,10,15,30),(1,2,3,6))]
assert len(set(twists)) == 256
ds = sorted(set(d for row in twists for d in row))
def local_filter(twists,p,k):
    mod = p**k
    sqmod = {n*n%mod for n in range(mod)}
    values = {d:{d*n%mod for n in sqmod} for d in ds}
    flags = [[0]*mod for _ in forms]
    for i in range(6):
        by = {d:0 for d in ds}
        for j,c in enumerate(twists):
            by[c[i]] |= 1<<j
        for d in ds:
            for n in values[d]:
                flags[i][n] |= by[d]
    units = (1,3,5,7) if p==2 else (1,next(n for n in range(2,p) if pow(n,(p-1)//2,p)==p-1))
    good = 0
    for a,bound in ((True,range(mod)),(False,range(0,mod,p))):
        for v in bound:
            m,n = (v,1) if a else (1,v)
            vals = [(A*m+B*n)%mod for A,B in forms]
            for u in units:
                b = (1<<len(twists))-1
                for i,x in enumerate(vals):
                    b &= flags[i][u*x%mod]
                    if not b:
                        break
                good |= b
    return [t for j,t in enumerate(twists) if good>>j & 1]

for p,k in [(2,11),(3,6),(5,4),(7,4)]+[(int(p),1) for p in primerange(11,101)]:
    prev = len(twists)
    twists = local_filter(twists,p,k)
    if len(twists) != prev:
        print("local twist sieve",p**k,prev,"->",len(twists))
print("surviving twist tuples for the six ordered forms:",twists)
assert (6,2,1,6,1,3) in twists

# Check whether the paper's five-index covering construction has choices
# over Q rather than a quadratic/biquadratic field.
choices = Counter()
rational = set()
for J in combinations(T,3):
    n0,n1,n2 = J
    m0 = F(n1-n0,n2-n1)
    fields = []
    for k in sorted(set(T)-set(J)):
        m = F(k-n2,n2-n1)
        fields.append([sf(v.numerator*v.denominator) for v in
                       (m*(1+m),(1+m)*(m+m0+1),m*(m+m0+1))])
    for (a,A),(b,B) in product(enumerate(fields[0],1),enumerate(fields[1],1)):
        degree = 1 if A==B==1 else 2 if 1 in (A,B) or A==B else 4
        choices[degree] += 1
        if degree==1:
            rational.add((J,a,b))
print("GJ-X cover field degrees",dict(choices),"rational choices",sorted(rational))

# Independent bounded point search, not a completeness assertion:
# parametrize s²+3v²=49 from (7,0). Up to absolute signs this gives
# s=7|m²-3n²|/(m²+3n²). Test the other two relations by integer isqrt.
bound = 1000
found = set()
tested = 0
for m in range(1,bound+1):
    for n in range(1,bound+1):
        if gcd(m,n)!=1:
            continue
        M,N = 7*abs(m*m-3*n*n),m*m+3*n*n
        if 2*M < N:
            continue
        tested += 1
        if sq(3*(4*M*M-N*N)) and sq(6*(25*M*M-N*N)):
            found.add(F(M,N))
print("coprime conic parameters tested in the real interval:",tested,
      "bound",bound,"s found",list(map(str,sorted(found))))
for s in sorted(found):
    if s==1:
        print("s=1 is the constant induced progression, not a finite normalized intercept/step")
    else:
        print("nonconstant normalized intercept/step",(49-s*s)/(s*s-1))
```
