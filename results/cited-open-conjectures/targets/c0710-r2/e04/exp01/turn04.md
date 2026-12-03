```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt
from collections import Counter

S = (0,3,8,12,17,24,35,41,42,51,52,53,56)
sym = {(1,10):(5,1,2), (1,11):(1,2,1), (3,13):(1,13,3),
       (3,53):(1,9,1), (5,9):(3,1,1), (5,39):(15,1,1),
       (5,48):(6,4,1), (7,18):(6,1,1), (9,34):(6,3,1),
       (11,17):(11,1,1), (11,18):(6,3,1), (12,29):(1,63,4),
       (12,41):(1,133,12), (14,39):(6,7,1), (16,27):(6,4,1),
       (17,24):(2,6,1), (17,35):(35,1,1), (21,32):(6,8,1)}

# Strengthen the certificate: try to realize *each quadruple* by actual
# squares, not merely by a positive point on the necessary quotient.
def sqrtQ(v):
    r = F(isqrt(v.numerator),isqrt(v.denominator))
    assert r*r == v
    return r

def realize(b,c,d):
    e,f,g = b*c,b*d,c*d
    A2,A4 = e+f+g,e*f+e*g+f*g
    P = (F(0),F(b*c*d))
    def add(U,V):
        if U is None: return V
        if V is None: return U
        x,y = U
        z,w = V
        if x == z and y == -w: return None
        m = ((3*x*x+2*A2*x+A4)/(2*y) if x==z else (w-y)/(z-x))
        t = m*m-A2-x-z
        return t,m*(x-t)-y
    R = P
    if b+c == d:
        D,m,n = sym[b,c]
        x = F(D*m*m,n*n)-e
        R = x,sqrtQ((x+e)*(x+f)*(x+g))
    V = add(R,R)
    W = None
    for k in range(1,17):
        W = add(W,V)
        if W is None: break
        for sign in (1,-1):
            Q = add(P,(W[0],sign*W[1]))
            if Q is not None and Q[0]>0:
                t = Q[0]/(b*c*d)
                for j in (0,b,c,d):
                    sqrtQ(1+j*t)
                return sign*k,t

cache = {}
failed = Counter()
orders = Counter()
ks = Counter()
maxbits = 0
example = None
for i,j,k,l in combinations(S,4):
    h = gcd(gcd(j-i,k-i),l-i)
    typ = (b,c,d) = (j-i)//h,(k-i)//h,(l-i)//h
    if typ not in cache:
        cache[typ] = realize(b,c,d)
    ans = cache[typ]
    if ans is None:
        failed[typ] += 1
        continue
    idx,t = ans
    ks[idx] += 1
    t /= h
    A,q = t.denominator**2,t.denominator*t.numerator
    a = A-i*q
    roots = tuple(isqrt(a+u*q) for u in (i,j,k,l))
    assert q>0 and tuple(r*r for r in roots)==tuple(a+u*q for u in (i,j,k,l))
    maxbits = max(maxbits,abs(a).bit_length(),q.bit_length())
    if example is None or max(abs(a),q)<example[0]:
        example = (max(abs(a),q),(i,j,k,l),a,q,roots)
print("distinct primitive types:",len(cache),"symmetric placements:",
      sum(1 for i,j,k,l in combinations(S,4) if j+k==i+l))
print("quadruples realized by signed k:",sorted(ks.items()),"total",sum(ks.values()))
print("unresolved normalized types and multiplicities:",sorted(failed.items()))
print("largest bit length of constructed starts/steps:",maxbits)
print("smallest certificate (size, offsets, a, q, roots):",example)
print("benchmark in 57 terms:",[(i,isqrt(1+24*i)) for i in range(57)
                                if isqrt(1+24*i)**2==1+24*i])
```
