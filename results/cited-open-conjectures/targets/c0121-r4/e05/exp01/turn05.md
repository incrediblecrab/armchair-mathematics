```python
from collections import defaultdict, Counter
from functools import cache
from itertools import combinations, product
from math import comb
from fractions import Fraction

# Left hexagon: T=(14,15,24), endpoints 2,3, H=p02^r.
# At off=(-n,1-m,n-1), n=r+2-m, the two predicted rows are
# z^(m-1)(a+bz), z^(m-1)(a+d+bz).
# Right hexagon: T=(02,24,25), endpoints 1,3, H=p13^s.
# At off=(0,-s-1,-s), the predicted rows are 1 and 1+(s+1)z.
def choose(n,k):
    return comb(n,k) if 0<=k<=n else 0

def prediction(r,m,s):
    n=r+2-m
    a=choose(r+1,m-1)
    b=choose(r+1,m)
    d=n*choose(r,m-2)
    return (2*a+d, 2*b+(s+1)*a, (s+1)*b)

hits=[]
for r in range(61):
    for m in range(1,r+2):
        for s in range(21):
            A,B,C=prediction(r,m,s)
            if A>B<C:
                hits.append((r+s,r,m,s,A,B,C))
assert hits
degree,r,m,s,A,B,C=min(hits)
n=r+2-m
print("minimum r+s with a strict valley in parameter box:",
      "r,m,s,n",r,m,s,n,"A,B,C",A,B,C,flush=True)

def edge(i,j):
    return min(i,j),max(i,j)
def cross(e,f):
    i,j=e; k,l=f
    return i<k<j<l or k<i<l<j

N=10
z=(0,5)
T=(z,(1,4),(1,5),(2,4),(0,8),(6,8),(5,8))
factors=((2,9),(3,7),(0,2),(7,9))
offL=(-n,1-m,n-1)
offR=(0,-s-1,-s)
off=offL+offR
zero=(0,)*7
one={zero:1}
def compatible(seq):
    return not any(cross(e,f) for e,f in combinations(seq,2))
assert compatible(T) and len(set(T))==7 and compatible(factors)
U=list(factors)
for e in combinations(range(N),2):
    if e[1]-e[0] not in (1,N-1) and e not in U and compatible(U+[e]):
        U.append(e)
assert len(U)==7
print("initial seed",T,"monomial in compatible seed",tuple(U),
      "powers",(1,1,r,s,0,0,0),"fixed exponents",off,flush=True)

def mul(F,G):
    H=defaultdict(int)
    for x,a in F.items():
        for y,b in G.items():
            H[tuple(i+j for i,j in zip(x,y))]+=a*b
    return dict(H)

def power(F,k):
    H=one
    for _ in range(k):
        H=mul(H,F)
    return H

units={e:tuple(int(i==j) for j in range(7)) for i,e in enumerate(T)}
@cache
def p(e):
    if e in units:
        return {units[e]:1}
    i,j=e
    if j-i in (1,N-1):
        return one
    # Prefer any crossing seed edge other than z, for a direct computation
    # independent of performing the two prescribed Ptolemy allocations.
    f=next(d for d in T[1:]+T[:1] if cross(d,e))
    k,l=f
    H=Counter(mul(p(edge(i,k)),p(edge(j,l))))
    H.update(mul(p(edge(i,l)),p(edge(j,k))))
    return {tuple(i-j for i,j in zip(x,units[f])):a for x,a in H.items()}

HL=power(p((0,2)),r)
HR=power(p((7,9)),s)
def extract(F,off):
    return {x[0]:a for x,a in F.items() if x[1:]==off}

# Verify the grading selection and all four allocation contributions.
allocation=Counter()
for bits in product(range(2),repeat=2):
    left=HL
    right=HR
    for bit,u,v in zip(bits,(2,3),(9,7)):
        left=mul(left,p(edge((0,5)[bit],u)))
        right=mul(right,p(edge((5,0)[bit],v)))
    L=extract(left,offL+(0,0,0))
    R=extract(right,(0,0,0)+offR)
    contribution=Counter()
    for i,a in L.items():
        for j,b in R.items():
            contribution[i+j-2]+=a*b
    allocation.update(contribution)
    print("allocation",bits,"wing rows",sorted(L.items()),sorted(R.items()),
          "contribution",sorted(contribution.items()),flush=True)

# Independently extract the complete coordinate slice of p29*p37*p02^r*p79^s.
F=mul(mul(p((2,9)),p((3,7))),HL)
table=defaultdict(list)
for x,a in F.items():
    table[x[1:]].append((x[0],a))
actual=Counter()
for y,b in HR.items():
    complement=tuple(t-i for t,i in zip(off,y[1:]))
    for q,a in table.get(complement,()):
        actual[q+y[0]]+=a*b
expected={m-3:A,m-2:B,m-1:C}
print("direct full slice",sorted(actual.items()),"all unlisted exponents have coefficient 0",
      flush=True)
assert dict(actual)==dict(allocation)==expected
assert A>B<C and B*B<A*C
print("CERTIFIED: strict valley; B^2 =",B*B,"< AC =",A*C,
      "; B^2/(AC) =",Fraction(B*B,A*C),flush=True)
```
