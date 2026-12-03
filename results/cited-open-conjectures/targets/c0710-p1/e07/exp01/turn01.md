```python
from itertools import combinations
from functools import lru_cache
from math import gcd, isqrt
from collections import Counter
from pysat.solvers import Solver

def norm(I):
    I = sorted(I)
    g = gcd(*(x-I[0] for x in I))
    return tuple((x-I[0])//g for x in I)

def rev(I):
    return tuple(I[-1]-x for x in I[::-1])

def canon(I):
    J = norm(I)
    return min(J, rev(J))

@lru_cache(None)
def sqclass(n):
    k, m = 2, n
    while k*k <= abs(m):
        while m % (k*k) == 0:
            m //= k*k
        k += 1
    return m

def fields(J, x):
    return {sqclass((x-a)*(x-b)) for a,b in combinations(J,2)}

def only_biquadratic(I):
    for J in combinations(I,3):
        x,y = sorted(set(I)-set(J))
        A,B = fields(J,x),fields(J,y)
        if 1 in A or 1 in B or A & B:
            return False
    return True

# These are explicitly unresolved in section 7, or inherited by
# the recursive definition of NC(k) from an exhibited member of NC(k).
seeds = [
    (0,1,2,6,10), (0,3,5,6,10), (0,2,4,5,11), (0,2,5,7,11),
    (0,1,5,8,11), (0,1,6,8,11), (0,1,2,7,12,15),
    (0,1,6,8,11,19,23), (0,1,3,11,17,22,23,30),
    (0,2,4,13,14,19,30,33,41), (0,2,7,14,17,24,37,40,43,48)]
named = {canon(J) for I in seeds for J in combinations(I,5)}
patterns = {canon((0,)+s) for s in combinations(range(1,19),4)}
biq = {I for I in patterns if only_biquadratic(I)}
allowed = biq | (named & patterns)
print("short classes; all-biquadratic; additional explicitly unresolved:",
      len(patterns),len(biq),len(allowed-biq),flush=True)

# Search conservatively: even forbid every short class of unknown status
# unless we have a specific reason it escaped the published classification.
def copies(I):
    for d in range(1,56//I[-1]+1):
        for t in range(57-d*I[-1]):
            yield tuple(t+d*x for x in I)

def negedge(I):
    return [-(x+1) for x in I]

clauses = [[1]]
for I in sorted(patterns-allowed):
    for K in {I,rev(I)}:
        clauses.extend(negedge(T) for T in copies(K))

def has_symmetric_point(a,b):
    # For c=a+b, the curve is y^2=x(x+a^2)(x+b^2).
    # Eightfold doubling is unnecessary: test [8]P != O via three doublings.
    A,B=a*a,b*b
    for h in (1,2,3,4):
        H=h*h
        for X in range(-B*H,min(2200, B*H+501)):
            if gcd(X,h)>1 or X in (0,-A*H,-B*H,a*b*H,-a*b*H):
                continue
            v=X*(X+A*H)*(X+B*H)
            if v<=0: continue
            Y=isqrt(v)
            if Y*Y!=v: continue
            from fractions import Fraction as F
            x,y=F(X,H),F(Y,h**3)
            for _ in range(3):
                if not y: break
                m=(3*x*x+2*(A+B)*x+A*B)/(2*y)
                z=m*m-A-B-2*x
                x,y=z,m*(x-z)-y
            else:
                return True
    return False

symmetric=set()
sym_ok=0
for c in range(3,57):
    for a in range(1,(c+1)//2):
        b=c-a
        if gcd(a,b)>1: continue
        if has_symmetric_point(a,b):
            sym_ok+=1
        else:
            symmetric.add((0,a,b,c))

# Remove also the possible nonsymmetric exceptional torsion family (Remark 10),
# in both orientations, rather than relying on any rank conjecture.
exceptional=set()
for a,b in combinations(range(1,8),2):
    if (a+b)**2<=56 and gcd(a,b)==1:
        I=(0,a*a,b*b,(a+b)**2)
        exceptional.update((I,rev(I)))
for I in symmetric|exceptional:
    clauses.extend(negedge(T) for T in copies(I))
print("symmetric quartet classes retained/withheld:",sym_ok,len(symmetric),
      "exceptional oriented:",len(exceptional),"total clauses:",len(clauses),flush=True)

def show(S):
    U=Counter(canon(J) for J in combinations(S,5) if norm(J)[-1]<=18)
    assert len(S)==13 and S[0]==0 and set(U)<=allowed
    assert all(norm(J) not in symmetric|exceptional for J in combinations(S,4))
    print("SURVIVOR",S,"mask",hex(sum(1<<s for s in S)))
    print("short classes: (representative, multiplicity, reason)")
    for I,n in sorted(U.items(),key=lambda z:(z[0][-1],z[0])):
        print(I,n,"named" if I in named else "biquadratic")
    print("symmetric quartets:",[J for J in combinations(S,4) if norm(J)==rev(norm(J))])

from pysat.card import CardEnc,EncType
for shift in (0,2,-1,None):
    if shift is None:
        extra=CardEnc.equals(lits=list(range(2,58)),bound=12,top_id=57,
                             encoding=EncType.seqcounter).clauses
    else:
        edges=[0]+[(j*56)//12+shift for j in range(1,12)]+[56]
        extra=[]
        for lo,hi in zip(edges,edges[1:]):
            bucket=list(range(lo+2,hi+2))
            extra.append(bucket)
            extra.extend([-i,-j] for i,j in combinations(bucket,2))
    with Solver(name='cadical195',bootstrap_with=clauses+extra) as s:
        s.conf_budget(18000)
        res=s.solve_limited()
        print("search",shift,res,s.accum_stats(),flush=True)
        if res:
            show(tuple(v-1 for v in s.get_model() if 1<=v<=57))
            break
```
