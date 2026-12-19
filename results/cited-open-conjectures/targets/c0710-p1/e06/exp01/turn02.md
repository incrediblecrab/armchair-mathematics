```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
from collections import Counter

S = (0,1,2,5,7,12,15,22,26,35,40,51,53)
cutoff = 1048576

def add(P,Q,A,B):
    if P is None: return Q
    if Q is None: return P
    x,y = P
    u,v = Q
    if x == u:
        if y == -v: return None
        m = (3*x*x+2*(A+B)*x+A*B)/(2*y)
    else:
        m = (v-y)/(u-x)
    w = m*m-A-B-x-u
    return w, m*(x-w)-y

def infinite(P,A,B):
    D = add(P,P,A,B)
    if D is None: return False
    T = add(D,P,A,B)
    if T is None or T[1] == 0: return False
    U = add(D,D,A,B)
    return U is not None and U[1] != 0

@lru_cache(None)
def generator(a,b,c):
    A,B = a*(c-b),b*(c-a)
    P = (F(a*b),F(a*b*c))
    if infinite(P,A,B): return P
    for d in (1,2,3,4):
        e = d*d
        for lo,hi in ((1,5001),(-B*e+1,-A*e)):
            for n in range(lo,hi):
                if gcd(n,d) != 1: continue
                v = n*(n+A*e)*(n+B*e)
                r = isqrt(v)
                if r*r == v:
                    R = F(n,e), F(r,d**3)
                    if infinite(R,A,B): return R
    raise AssertionError((a,b,c))

def witness(I):
    i,j,k,l = I
    d = gcd(j-i,k-i,l-i)
    a,b,c = (j-i)//d,(k-i)//d,(l-i)//d
    A,B = a*(c-b),b*(c-a)
    P = (F(a*b),F(a*b*c))
    R = generator(*min((a,b,c),(c-b,c-a,c)))
    D = add(R,R,A,B)
    M = None
    for t in range(1,65):
        M = add(M,D,A,B)
        for sign in (1,-1):
            W = add(P,(M[0],sign*M[1]),A,B)
            if W is None: continue
            # x=ab+abc*d*q/w²; require w² to be the reduced denominator
            # so the progression is primitive even on the undivided indices.
            h = (W[0]-a*b)/(a*b*c*d)
            q,v = h.numerator,h.denominator
            if q <= cutoff or isqrt(v)**2 != v: continue
            a0 = v-i*q
            assert gcd(a0,q) == 1
            terms = tuple(a0+q*n for n in I)
            roots = tuple(isqrt(u) for u in terms)
            assert all(u>0 and r*r==u for u,r in zip(terms,roots))
            return sign*t,q,a0,roots
    return None

stats = Counter()
missed = []
smallest = None
maxbits = 0
for I in combinations(S,4):
    w = witness(I)
    if w is None:
        missed.append(I)
        continue
    t,q,a0,roots = w
    stats[t] += 1
    maxbits = max(maxbits,q.bit_length())
    row = (q,I,a0,roots,t)
    if smallest is None or row<smallest: smallest = row
print("Primitive, positive-step certificates verified:",sum(stats.values()),"/ 715")
print("Signed multiplier histogram:",sorted(stats.items()))
print("Smallest (q, indices, initial term at 0, roots, multiplier):",smallest)
print("Maximum step bit length:",maxbits,"uncertified quartets:",missed)
print("Benchmark hits:",[n for n in range(57) if isqrt(1+24*n)**2==1+24*n])
print("Extra index in S:",53,"benchmark term:",1+24*53,
      "neighboring squares:",isqrt(1+24*53)**2,(isqrt(1+24*53)+1)**2)
```
