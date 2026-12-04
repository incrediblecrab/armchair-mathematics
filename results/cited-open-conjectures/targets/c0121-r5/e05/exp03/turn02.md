```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from math import comb
import sympy as sp

# Independent Ptolemy factorization. The variables U,V,X below are bookkeeping
# variables until the indicated Laurent monomials/binomials are substituted.
a,b,c,d,e,z = sp.symbols("a b c d e z")
u, v, x = d*(1+b)/(a*c), c*(d+z)/(b*e), b/d
p04, p13, p06 = (b+d)/c, (1+b)/a, (d+z)/e
ptolemy = ((1+p04*p13)/b, (p04+p06)/d, (1+((c+d*p13)/b)*p06)/d)
reduced = ((1+u+u*x)/b, (1+x+x*v)/c, (1+v+v*u)/d)
assert all(sp.cancel(f-g)==0 for f,g in zip(ptolemy,reduced))

# H[A,k](X) = [U^A V^k](1+U+UX)^i(1+X+XV)^j(1+V+VU)^h.
# Build it by multiplying unit-weight trinomials, with no Laurent expansion.
steps = (((0,0,0),(1,0,0),(1,0,1)),
         ((0,0,0),(0,0,1),(0,1,1)),
         ((0,0,0),(0,1,0),(1,1,0)))
tables = {}
stats = Counter()
worst = Fraction(0)
for powers in permutations((1,2,3)):
    P = {(0,0,0):1}
    for power,S in zip(powers,steps):
        for _ in range(power):
            Q = Counter()
            for (A,k,w),n in P.items():
                for aa,kk,ww in S:
                    Q[A+aa,k+kk,w+ww] += n
            P = Q
    assert sum(P.values()) == 3**6
    H = defaultdict(Counter)
    for (A,k,w),n in P.items():
        H[A,k][w] = n
    tables[powers] = H
    for (A,k),row in H.items():
        stats["nonempty H"] += 1
        stats["nonsingleton H"] += len(row)>1
        stats["gapped H"] += len(row) != max(row)-min(row)+1
        for w in range(min(row)+1,max(row)):
            l,m,r = row[w-1],row[w],row[w+1]
            stats["interior triples"] += 1
            stats["LC failures"] += l*r>m*m
            stats["positive equalities"] += l*r==m*m and m>0
            if m and Fraction(l*r,m*m)>worst:
                worst = Fraction(l*r,m*m)
                wp = (powers,A,k,w,(l,m,r))
print("H profiles:",dict(stats),"max LR/C^2:",worst,wp)

def binom(n,r):
    return comb(n,r) if 0<=r<=n else 0

def local(powers,exps,t):
    # Exponents are in order (a,b,c,d,e). w is the exponent of X=b/d.
    i,j,h = powers
    E,B,G,D,F = exps
    A,k = -E,-F
    if G != k-A-j or (A,k) not in tables[powers]:
        return 0
    w = A-h+k-D-t
    return binom(k,t)*tables[powers][A,k][w]*binom(A,B+i+k-w)

def verify(pL,pR,left,right,K,qcoord,expected):
    # From the factorization q has finite bounds: 0<=w<=i+j, 0<=u'<=A,
    # 0<=t<=k, with B=-i-k+u'+w and D=A-h+k-t-w.
    i,j,h = pL
    A,k = -left[0],-left[4]
    lo,hi = ((-i-k,A+j-k) if qcoord==1 else (A-h-i-j,A-h+k))
    row = {}
    for q in range(lo,hi+1):
        alpha = list(left)
        alpha[qcoord] = q
        n = sum(local(pL,alpha,t)*local(pR,right,K-t) for t in range(k+1))
        if n:
            row[q] = n
    q0,values = expected
    assert row == dict(enumerate(values,q0)), row
    ratios = [(Fraction(row[q-1]*row[q+1],n*n),q) for q,n in row.items()
              if q-1 in row and q+1 in row]
    print("verified extremal row",qcoord,row,"max ratio and center",max(ratios))

verify((2,1,3),(2,1,3),(-5,None,-3,2,-3),(-5,-1,-3,2,-3),3,1,
       (-5,(5,835,4910,12205,16250,12205,4910,835,5)))
verify((3,1,2),(2,1,3),(-5,-1,-4,None,-2),(-4,-2,-2,1,-3),2,3,
       (-1,(6,528,8808,30480,33630,13560,1440)))
```
