```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb

seed = ((0,2),(2,4),(4,6),(0,6),(0,4),(6,8))
arcs = ((3,5),(1,7),(1,3),(5,7),(1,5),(0,7))
zero = (0,)*6
unit = [tuple(int(i == j) for i in range(6)) for j in range(6)]

def mul(P,Q):
    R = defaultdict(int)
    for x,u in P.items():
        for y,v in Q.items():
            R[tuple(a+b for a,b in zip(x,y))] += u*v
    return dict(R)

@cache
def p(i,j):
    if j == i+1 or (i,j) == (0,8):
        return {zero:1}
    if (i,j) in seed:
        return {unit[seed.index((i,j))]:1}
    u,v = next((u,v) for u,v in seed if i<u<j<v or u<i<v<j)
    a,b,c,d = sorted((i,j,u,v))
    R = defaultdict(int, mul(p(a,b),p(c,d)))
    for x,w in mul(p(a,d),p(b,c)).items():
        R[x] += w
    k = seed.index((u,v))
    return {tuple(t-int(l==k) for l,t in enumerate(x)):w for x,w in R.items()}

# Laurent exponent = g + Qh. Increasing h_A,...,h_E together by one
# fixes the first five Laurent exponents and decreases the F exponent by one.
def Q(h):
    A,B,C,D,E,F = h
    return (B-E,E-A,D-E,E+F-C,A-B+C-D,-D)

def shift(t):
    r,s,a,b,c,d = t
    return (-a,-r,-b,-s,-c,-d)

def laurent(t,h):
    return tuple(a+b for a,b in zip(shift(t),Q(h)))

rules = (
    lambda A,B,C,D,E,F: A==D==F==0 and C<=E<=B,
    lambda A,B,C,D,E,F: B==C==0 and A<=E<=D and F<=D,
    lambda A,B,C,D,E,F: C==D==E==F==0 and B<=A,
    lambda A,B,C,D,E,F: A==B==E==0 and F<=D<=C,
    lambda A,B,C,D,E,F: B==D==F==0 and max(A,C)<=E,
    lambda A,B,C,D,E,F: A==B==C==D==E==0,
)
H = [[h for h in product(range(2),repeat=6) if rule(*h)] for rule in rules]
for i,arc in enumerate(arcs):
    assert {laurent(unit[i],h):1 for h in H[i]} == p(*arc)
assert Q((1,1,1,1,1,0)) == (0,0,0,0,0,-1)
print("Ptolemy-verified single-factor term counts:",list(map(len,H)),flush=True)

base = 32
U = [base**i for i in range(6)]
step = sum(U[:5])
def pack(h):
    return sum(a*b for a,b in zip(h,U))
def unpack(k):
    return tuple((k//u)%base for u in U)
terms = [list(map(pack,S)) for S in H]

def expansion(t):
    P = {0:1}
    for i in sorted(range(6),key=lambda j:len(terms[j])):
        for _ in range(t[i]):
            R = defaultdict(int)
            for x,w in P.items():
                for y in terms[i]:
                    R[x+y] += w
            P = dict(R)
    return P

# For the large subproduct, E splits as t and E-t. After fixing
# the sets at B,C,D,A,F, the two free selections have pool sizes
# B-C and D-A and must select E-C-A elements in total.
def choose(n,k):
    return comb(n,k) if 0<=k<=n else 0
def head(r,s,h):
    A,B,C,D,E,F = h
    if not (0<=C<=B<=r and 0<=A<=D<=s and 0<=F<=D):
        return 0
    return (comb(r,B)*comb(B,C)*comb(s,D)*comb(D,A)*comb(D,F)
            *choose(B-C+D-A,E-C-A))

r,s = 4,5
P = expansion((r,s,0,0,0,0))
for h in product(range(s+1),range(r+1),range(r+1),range(s+1),range(r+s+1),range(s+1)):
    assert head(r,s,h) == P.get(pack(h),0)
print("E-split Vandermonde formula verified on the full (4,5) height box.",flush=True)

def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in compositions(n-i,k-1):
                yield (i,)+rest

best = None
tot = [0,0,0]
for degree in range(4,10):
    stats = [0,0,0]
    for v in compositions(degree-4,6):
        t = tuple(x+int(i<4) for i,x in enumerate(v))
        P = expansion(t)
        rows = {}
        for x,D in P.items():
            k = (x//U[3])%base
            # The signed digits of this row key are in [-9,9], so
            # base 32 cannot identify distinct rows.
            key = x-k*step
            if key not in rows:
                rows[key] = [k,k,1]
            else:
                z = rows[key]
                z[0],z[1],z[2] = min(z[0],k),max(z[1],k),z[2]+1
            L,R = P.get(x+step,0),P.get(x-step,0)
            if L and R:
                stats[2] += 1
                n,d = D*D,L*R
                if best is None or n*best[1]<best[0]*d:
                    best = (n,d,t,laurent(t,unpack(x)),(L,D,R))
                if n<d:
                    print("LOG-CONCAVITY FAILURE: powers, central Laurent exponent, consecutive coefficients",
                          t,laurent(t,unpack(x)),(L,D,R))
                    raise SystemExit
        for key,(lo,hi,count) in rows.items():
            if hi-lo+1 != count:
                h = unpack(key+lo*step)
                print("UNIMODALITY FAILURE: powers, fixed exponents, first q, row in increasing q",
                      t,laurent(t,h)[:5],-t[5]-hi,
                      [P.get(key+k*step,0) for k in range(hi,lo-1,-1)])
                raise SystemExit
        stats[0] += 1
        stats[1] += len(rows)
    tot = [a+b for a,b in zip(tot,stats)]
    print("degree",degree,"tuples, complete nonempty F-rows, interior triples:",*stats,flush=True)
print("small exhaustive totals:",*tot)
print("minimum D^2/(LR):",Fraction(best[0],best[1]),
      "powers, central Laurent exponent, (L,D,R):",*best[2:])
```
