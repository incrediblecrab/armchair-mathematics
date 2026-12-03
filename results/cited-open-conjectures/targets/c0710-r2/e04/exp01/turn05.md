```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt
from collections import Counter
from functools import cache

S = (0,3,8,12,17,24,35,41,42,51,52,53,56)
caps = [(4,3),(7,4),(12,5),(15,6),(22,7),(26,8),(35,9),(40,10),(51,11),(52,12)]
maxima = []
for L,K in caps:
    M = max(sum(s in range(i,min(57,i+L*d),d) for s in S)
            for i in range(57) for d in range(1,57))
    assert M <= K
    maxima.append((L,M))
print("maximum support counts on affine windows of at most L terms:", maxima)

# Self-contained certificate decoder; no lookup table of elliptic points.
@cache
def direction(b,c,d):
    e,f,g = b*c,b*d,c*d
    A,B = e+f+g,e*f+e*g+f*g
    P = (F(0),F(b*c*d))
    def add(U,V):
        if U is None: return V
        if V is None: return U
        x,y = U
        z,w = V
        if x==z and y==-w: return None
        m = ((3*x*x+2*A*x+B)/(2*y) if x==z else (w-y)/(z-x))
        t = m*m-A-x-z
        return t,m*(x-t)-y
    R = P
    n_used = 0
    if b+c==d:
        for n in range(1,13):
            for v in range(1,b*c*n*n):
                if gcd(v,n)!=1: continue
                L = v*(v+(b*n)**2)*(v+(c*n)**2)
                w = isqrt(L)
                if w*w==L:
                    R = F(v,n*n)-e,F(w,n**3)
                    n_used = n
                    break
            if n_used: break
        assert n_used
    assert R[1]**2 == (R[0]+e)*(R[0]+f)*(R[0]+g)
    V = add(R,R)
    Q = P
    for k in range(1,17):
        Q = add(Q,V)
        if Q is not None and Q[0]>0:
            return Q[0]/(b*c*d),k,n_used
    raise AssertionError((b,c,d))

tally = Counter()
denoms = Counter()
maxbits = 0
for i,j,k,l in combinations(S,4):
    h = gcd(j-i,k-i,l-i)
    u,m,n = direction((j-i)//h,(k-i)//h,(l-i)//h)
    t = u/h
    D,N = t.denominator,t.numerator
    q = N*D
    a = D*D-i*q
    assert q>0
    for s in (i,j,k,l):
        v = a+s*q
        assert v>0 and isqrt(v)**2==v
    tally[m] += 1
    denoms[n] += 1
    maxbits = max(maxbits,abs(a).bit_length(),q.bit_length())
print("verified quadruples, distinct types:",sum(tally.values()),direction.cache_info().currsize)
print("first positive k in P+2kR:",sorted(tally.items()))
print("seed denominator n (0 means R=P):",sorted(denoms.items()))
print("maximum bit length of a or q:",maxbits)
```
