```python
from math import comb
from fractions import Fraction
from itertools import product

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def K(n,k,r):
    # Sum of a fixed r-character over the shell of inputs of weight k.
    return sum((-1)**j*C(r,j)*C(n-r,k-j) for j in range(k+1))

profiles=[(36,-72,52),(36,-64,44),(36,-56,36),(36,-48,28),(36,-64,12)]
for Q in profiles:
    D=(1,3,5)
    endpoint=sum(Q)//16
    marked=sum(d*q for d,q in zip(D,Q))//(16*endpoint)
    print("profile",Q,"endpoint",endpoint,"marked",marked)
    counts=[Fraction(16*C(13,k)-sum(K(13,k,d)*q for d,q in zip(D,Q)),32) for k in range(7)]
    print("negative counts",counts)
    # The four-set and lower congruences give values 16 mod 32.
    # A norm <=256 then gives values +-16. Impose shell sums of
    # these consequences on the coefficients, separately at each vertex.
    slack=256-102-abs(Q[1])-abs(Q[2])
    opts={}
    for a,e in product(range(2,4),range(2)):
        rows=[]
        for b in range(Q[1]-slack//2,slack//2+1):
            c=16*endpoint*e-a-b
            if not -slack//2 <= c <= Q[2]+slack//2: continue
            inside=(a,b,c)
            valid=True
            for k,sgn in product(range(7),[1,-1]):
                s=sum((q-v)*K(12,k,d)+sgn*v*K(12,k,d-1) for d,q,v in zip(D,Q,inside))
                N=C(12,k)
                if (16*N-s)%32 or abs(s)>16*N:
                    valid=False
                    break
            if valid: rows.append((b,c))
        opts[a,e]=rows
        print(" a, marked",a,e,"allowed (cubic incidence,quintic incidence)", rows)
    # Exact Minkowski sum, recording the number of marked vertices.
    dp={(0,0)}
    for a in [3]*10+[2]*3:
        dp={(m+e,B+b) for m,B in dp for e in range(2) for b,c in opts[a,e] if m+e<=marked}
    print("vertex constraints survive:",(marked,3*Q[1]) in dp)
```
