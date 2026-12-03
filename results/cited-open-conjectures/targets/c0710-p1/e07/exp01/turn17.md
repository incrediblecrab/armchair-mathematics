```python
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd, isqrt

S = (0,1,2,7,15,23,24,34,38,45,52,53,55)
cut = 1 << 20

def normal(J):
    t = J[0]
    d = gcd(*(j-t for j in J))
    return t,d,tuple((j-t)//d for j in J)

def square(x):
    return x >= 0 and isqrt(x)**2 == x

@lru_cache(None)
def cert(d,a,b,c):
    A,B = a*(c-b),b*(c-a)
    P = (F(a*b), F(a*b*c))
    def add(T,U):
        if T is None: return U
        if U is None: return T
        x,y = T
        v,w = U
        if x == v:
            if y == -w: return None
            m = (3*x*x+2*(A+B)*x+A*B)/(2*y)
        else:
            m = (y-w)/(x-v)
        z = m*m-A-B-x-v
        return z,m*(x-z)-y
    def test(R,key):
        D = add(R,R)
        if D is None: return
        U = V = P
        for k in range(1,9):
            U,V = add(U,D),add(V,(D[0],-D[1]))
            for s,W in ((k,U),(-k,V)):
                if W is None: continue
                r = (W[0]-a*b)/(d*a*b*c)
                q,v = r.numerator,r.denominator
                if q>cut and all(square(v+d*q*j) for j in (0,a,b,c)):
                    return key,s,q,v
    ans = test(P,None)
    if ans: return ans
    for h,lo,hi in ((1,-4000,4000),(2,-7000,1600),(3,-14000,2500),
                    (4,-24000,3000),(5,-24000,4000)):
        H = h*h
        for X in sorted(range(max(-B*H,lo),hi+1),key=lambda x:(abs(x),x)):
            if gcd(X,h)>1: continue
            u = X*(X+A*H)*(X+B*H)
            if u<=0 or not square(u): continue
            Y = isqrt(u)
            ans = test((F(X,H),F(Y,h**3)),(X,h))
            if ans: return ans
    raise AssertionError((d,a,b,c))

rows = []
for J in combinations(S,4):
    t,d,(_,a,b,c) = normal(J)
    key,k,q,v = cert(d,a,b,c)
    z = v-t*q
    assert q>cut and gcd(q,z)==1 and all(square(z+q*n) for n in J)
    H = tuple(j for j in range(57) if square(z+j*q))
    rows.append((key,k,q,z,J,H))

aux = [key for key,_,_,_,_,_ in rows if key is not None]
print("quartets",len(rows),"using P",len(rows)-len(aux),"using another R",len(aux))
print("sufficient integral search range per denominator",
      {h:(min(X for X,g in aux if g==h),max(X for X,g in aux if g==h))
       for h in sorted({g for X,g in aux})})
print("largest necessary |k| in this construction",max(abs(k) for _,k,*_ in rows))
print("57-term hit counts of witnesses",sorted(Counter(len(H) for *_,H in rows).items()))
key,k,q,z,J,H = min(rows,key=lambda row:row[2])
print("smallest witness step in this construction",q,"initial",z,"quartet",J,
      "roots",tuple(isqrt(z+j*q) for j in J))

copies = [(J,*normal(J)) for J in combinations(S,5) if normal(J)[2][-1]<=18]
assert len(copies)==3
for J,t,d,I in copies:
    print("short copy",J,"t,d,I",t,d,I)
print("benchmark where it first misses S:",
      next((j,1+24*j,isqrt(1+24*j)) for j in S if not square(1+24*j)))
print("actual counts in 56 and 57 terms:",
      [(N,sum(square(1+24*j) for j in range(N))) for N in (56,57)])
```
