```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
from collections import Counter
from hashlib import sha256

S = (0,1,2,5,7,12,15,22,26,35,40,51,53)
K = 1048576

def add(P,Q,A,B):
    if P is None: return Q
    if Q is None: return P
    x,y = P
    u,v = Q
    if x == u and y == -v: return None
    m = ((3*x*x+2*(A+B)*x+A*B)/(2*y) if x == u else (v-y)/(u-x))
    w = m*m-A-B-x-u
    return w,m*(x-w)-y

def witness(I,d,a,b,c,A,B,P,R):
    D = add(R,R,A,B)
    M = None
    for t in range(1,6):
        M = add(M,D,A,B)
        if M is None: continue
        for sign in (1,-1):
            W = add(P,(M[0],sign*M[1]),A,B)
            if W is None: continue
            h = (W[0]-a*b)/(a*b*c*d)
            q,v = h.numerator,h.denominator
            if q <= K or isqrt(v)**2 != v: continue
            a0 = v-I[0]*q
            terms = [a0+n*q for n in I]
            if min(terms)<=0: continue
            roots = tuple(map(isqrt,terms))
            if gcd(q,a0)==1 and all(r*r==u for r,u in zip(roots,terms)):
                return q,a0,roots
    return None

@lru_cache(None)
def alternate(A,B):
    for d in (1,2,3,4):
        e = d*d
        for lo,hi in ((1,5001),(-B*e+1,-A*e)):
            for n in range(lo,hi):
                if gcd(n,d)!=1: continue
                z = n*(n+A*e)*(n+B*e)
                r = isqrt(z)
                if z!=r*r: continue
                R = F(n,e),F(r,d**3)
                D = add(R,R,A,B)
                T = add(D,R,A,B)
                U = add(D,D,A,B)
                if D and T and T[1] and U and U[1]: return R
    raise AssertionError((A,B))

extra = {}
digest = sha256()
progressions = set()
steps = []
for I in combinations(S,4):
    i,j,k,l = I
    d = gcd(j-i,k-i,l-i)
    a,b,c = (j-i)//d,(k-i)//d,(l-i)//d
    A,B = a*(c-b),b*(c-a)
    P = (F(a*b),F(a*b*c))
    w = witness(I,d,a,b,c,A,B,P,P)
    if w is None:
        R = alternate(A,B)
        extra[A,B] = tuple(map(str,R))
        w = witness(I,d,a,b,c,A,B,P,R)
    assert w is not None, I
    q,a0,roots = w
    digest.update((",".join(map(str,(*I,q,a0,*roots)))+"\n").encode("ascii"))
    steps.append(q)
    progressions.add((q,a0))

def hits(q,a0):
    return tuple(n for n in range(57) if (u:=a0+n*q)>=0 and isqrt(u)**2==u)

hist = Counter()
for q,a0 in progressions:
    hist[len(hits(q,a0))] += 1
bench = hits(24,1)
print("quartets / min step / maximum step bits:",len(steps),min(steps),max(steps).bit_length())
print("exceptional (A,B): (x_R,y_R), otherwise use R=P:",sorted(extra.items()))
print("certificate SHA256 (i,j,k,l,q,a0,r_i,r_j,r_k,r_l CSV lines):",digest.hexdigest())
print("distinct progressions:",len(progressions),"57-term hit histogram:",sorted(hist.items()))
print("benchmark:",bench,"Q(57;24,1) =",len(bench))
```
