```python
from math import comb
from fractions import Fraction as Q
from collections import Counter

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def layers(c,n):
    return [sum(x*C(n-i,j-i) for i,x in enumerate(c)) for j in range(n+1)]

def levels(c):
    # Coefficients of 32 B((1+z)/2).
    return tuple(sum(c[t]*C(t,k)*2**(5-t) for t in range(k,6)) for k in range(6))

def en(t,m):
    q,r=divmod(abs(t),m)
    return m*q*q+r*(2*q+1)

stages=Counter()
last=[]
for a in range(-19,1):
    for s in range(-14,1):
        for q in range(-8-2*(a+s),9-2*(a+s)):
            b,c=s-a+q,-q
            B=(0,1-3*a,11*a-3*b,-8*a+11*b-3*c,-8*b+11*c,-8*c)
            d=1+Q(15,8)*(a+Q(3,8)*b+Q(9,64)*c)
            if d*d<=5: continue
            stages["slope"]+=1
            if any(not 0<=z<=C(80,j) for j,z in enumerate(layers(B,80))): continue
            stages["layers80"]+=1
            L=levels(B)
            T=L[0]*(32-L[0])
            if T<sum(map(abs,L[1:])): continue
            stages["integer Parseval"]+=1
            cap=min(80,(5*T-sum((5-j)*abs(L[j]) for j in range(1,6)))//16)
            if cap<5 or any(not 0<=z<=C(cap,j) for j,z in enumerate(layers(B,cap))): continue
            stages["layers at influence cap"]+=1
            last.append(((a,b,c),cap))
print("whole-gate sieve:",stages,last)

B=(0,1,-12,59,-87,40)
L=levels(B)
m=43
hist=Counter()
# Try replacing most of the final restriction sieve with just the elementary
# uniform inequality sum_{k>=1}|L_k| <= L_0(32-L_0) on *both* restrictions.
# Collect all surviving models to determine which layer inequalities are needed.
badsets=[]
for l in range(-m,-11):
    for e in range(2):
        for r in range(-2*m,2*m+1):
            for h0 in range(-16,17):
                even,odd=8*(1+e)-h0,8*(e-1)
                h3=2*(r+l)-odd//2
                h4=2*(r-l)-even
                h=(h0,odd-h3,even-h4,h3,h4)
                x=h+(0,)
                y=(0,)+h
                A=tuple(L[k]-x[k]-y[k] for k in range(6))
                Z=tuple(L[k]+x[k]-y[k] for k in range(6))
                if any(sum(map(abs,R[1:]))>R[0]*(32-R[0]) for R in (A,Z)): continue
                hist["both restriction norms"]+=1
                v=[sum(h[k]*C(k,j)*2**j*(-1)**(k-j) for k in range(j,5)) for j in range(5)]
                if any(z%16 for z in v): continue
                hist["also integral"]+=1
                D=tuple(z//16 for z in v)
                F=tuple(t-u for t,u in zip(B,(0,)+D))
                G=tuple(t+u for t,u in zip(F,D+(0,)))
                bad=frozenset((i,j) for i,poly in enumerate((F,G))
                              for j,z in enumerate(layers(poly,m)) if not 0<=z<=C(m,j))
                badsets.append(bad)
                if bad: continue
                hist["also layers"]+=1
                if sum(en(t,C(m,j))+en(L[j+1]-t,C(m,j+1)) for j,t in enumerate(h))>220: continue
                hist["also split energy"]+=1
                print("possible exceptions after simplified checks:",D,A,Z)
print("simplified split:",hist)
rem=[z for z in badsets if z]
cover=[]
while rem:
    key,count=Counter(k for z in rem for k in z).most_common(1)[0]
    cover.append((key,count))
    rem=[z for z in rem if key not in z]
print("sufficient restriction layers for nonempty bad sets, with elimination counts:",cover)
```
