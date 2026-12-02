```python
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from math import comb, factorial, prod

# Expand each normalized column in the rising factorials A_n=(x)_n.
# Local inverse with y=1-exp(-w):
# (g(u+w)-g(u))/g'(u) = y(1-q H_b(y)),
# [y^h] H_b = prod_{i=2}^h(i-b)/(h+1)! for h>=1.
@cache
def H(h,d):
    if h<1: return Q(0)
    a=[1]+[0]*d
    for i in range(2,h+1):
        a=[i*t-(a[n-1] if n else 0) for n,t in enumerate(a)]
    return Q(a[d],factorial(h+1))

@cache
def power(k,h,d):
    if not k: return Q(h==0 and d==0)
    return sum(H(i,v)*power(k-1,h-i,d-v)
               for i in range(1,h-k+2) for v in range(d+1))

@cache
def choices(j,l):
    if not l: return ((j,0,1),)
    out=[]
    for h in range(l,j):
        fall=factorial(j-1)//factorial(j-1-h)
        for k in range(1,l+1):
            c=fall*comb(j+k-1,k)*power(k,h,l-k)
            if c: out.append((j-h,k,c))
    return tuple(out)

@cache
def shifts(r,s):
    A=[]
    for T in combinations_with_replacement(range(r),s):
        v=[0]*r
        for t in T: v[t]+=1
        A.append(tuple(v))
    return A

def delta(E):
    return prod(b-a for a,b in combinations(E,2))

@cache
def weight(J,k,h):
    D=comb(len(J),2)
    a=[comb(D,i) for i in range(h+1)]
    for s,t in combinations(range(len(J)),2):
        v=J[t]-J[s]+k[t]-k[s]
        w=k[s]-k[t]
        a=[v*p+(w*a[i-1] if i else 0) for i,p in enumerate(a)]
    return a[h]

def groups(J):
    r=len(J)
    out=defaultdict(int)
    for L in range(4):
        for l in shifts(r,L):
            for A in product(*(choices(j,h) for j,h in zip(J,l))):
                N,k,C=zip(*A)
                w=weight(J,k,3-L)
                if L==1:
                    w+=delta([j+2*h for j,h in zip(J,k)])-delta([j+h for j,h in zip(J,k)])
                if w:
                    out[tuple(sorted(N))]+=w*prod(C)
    return {N:c for N,c in out.items() if c}

from sympy import ZZ, QQ
from sympy.polys.rings import ring
R,x=ring("x",QQ)
O,U=R.zero,R.one
@cache
def rise(n):
    return U if not n else (x+n-1)*rise(n-1)
@cache
def P(n):
    v=(x if n else U,O,O,O)
    for h in range(1,n):
        v=tuple((x+h)*v[p]+((n-h)*v[p-1] if p else O) for p in range(4))
    return v
@cache
def direct(J):
    if not J: return (U,O,O,O)
    i=len(J)-1
    a=[O]*4
    for v,j in enumerate(J):
        q=direct(J[:v]+J[v+1:])
        for p in range(4):
            a[p]+=(-1)**(v+i)*sum((P(i+j)[k]*q[p-k] for k in range(p+1)),O)
    return tuple(a)

tests=[J for r in range(1,6) for J in combinations(range(8),r)]
tests.extend([(1,2,4,7),(0,1,3,6,7,9),(3,4,5,6,7,8),(2,3,5,8,9,10,12)])
stats=Counter()
worst={}
for J in dict.fromkeys(tests):
    G=groups(J)
    neg=[(N,c) for N,c in G.items() if c<0]
    full=direct(J)[3]
    assert full==sum((prod((rise(n) for n in N),start=U)*R.domain(c.numerator,c.denominator)
                      for N,c in G.items()),O),J
    if any(c<0 for c in full.values()):
        print("DIRECT NEGATIVE",J,[(e,c) for e,c in full.items() if c<0])
        break
    stats[len(J),"minors"]+=1
    stats[len(J),"negative groups"]+=len(neg)
    stats[len(J),"positive groups"]+=len(G)-len(neg)
    if neg and len(J) not in worst: worst[len(J)]=(J,neg[0])
    if J==(1,2,3): print("J=(1,2,3), rising factorial groups:",sorted(G.items()))
print("Counts:",sorted(stats.items()))
print("First signed factorial groups per rank:",sorted(worst.items()))
```
