```python
from math import comb
from itertools import product
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from functools import lru_cache

def C(n,j):
    return comb(n,j) if 0 <= j <= n else 0

def counts(q,n):
    return tuple(sum(C(n-s,j-s)*v for s,v in enumerate(q)) for j in range(n+1))

def at_other_end(q):
    # Recenter at the opposite vertex and normalize the new value at zero to zero.
    t = tuple((-1)**i * sum(C(j,i)*q[j] for j in range(i,len(q))) for i in range(len(q)))
    return (0,) + tuple((1-2*t[0])*v for v in t[1:])

def gains(q,d):
    out = []
    for eps in (1,-1):
        a = np.array(q,dtype=float)*eps
        a[0] += (1-eps)//2
        a[1] -= 1
        for z in np.polynomial.polynomial.polyroots(a):
            if abs(z.imag)<1e-8 and 1e-8 < z.real < 1-1e-8:
                r=z.real
                slope=sum(i*q[i]*r**(i-1) for i in range(1,len(q)))
                if slope**2>d+1e-8:
                    out.append((eps,round(r,8),round(slope,8)))
    return out

@lru_cache(None)
def system(n,A,d):
    B=n-A
    lo=[(i,j) for i in range(A+1) for j in range(B+1) if i+j<=d]
    cells=list(product(range(A+1),range(B+1)))
    # Variables are aggregate monomial coefficients, not truth counts.
    M=np.array([[C(A-s,i-s)*C(B-t,j-t) for s,t in lo] for i,j in cells],float)
    cap=np.array([C(A,i)*C(B,j) for i,j in cells])
    E=[[int(s+t==k) for s,t in lo] for k in range(d+1)]
    E.append([int((s,t)==(1,0)) for s,t in lo])
    return np.vstack((M,-M)),np.r_[cap,cap*0],np.array(E),len(lo)

@lru_cache(None)
def lp(q,n):
    d=len(q)-1
    M,b,E,L=system(n,q[1],d)
    return linprog(np.zeros(L),A_ub=M,b_ub=b,A_eq=E,b_eq=list(q)+[q[1]],
                   bounds=(None,None),method="highs").success

cub=[]
for a in range(13):
    for e in (0,1):
        for v in range(13):
            b=(2*e-1)*v
            q=(0,a,3*e-2*a-b,b+a-2*e)
            B=counts(q,12)
            if all(0<=x<=C(12,j) for j,x in enumerate(B)) and lp(q,12) and lp(at_other_end(q),12):
                cub.extend([q,(1,)+tuple(-x for x in q[1:])])
print("LP-surviving cubic-or-lower profiles, including complements:",len(cub))
mux={}
for u,v in product(cub,repeat=2):
    q=(u[0],)+tuple(u[i]+v[i-1]-u[i-1] for i in (1,2,3))+(v[3]-u[3],)
    if q[0]==0 and q[4] and q not in mux and gains(q,4):
        mux[q]=(u,v)
print("potential gaining degree-four selectors:",len(mux))
for q,pair in list(mux.items())[:12]:
    print(q,pair,gains(q,4))

n=13
stats=Counter()
final=[]
for a,e,v,k in product(range(n+1),(0,1),range(n+1),range(-64,65)):
    if not k: continue
    b=(2*e-1)*v
    q=(0,a,3*e-2*a-b+k,b+a-2*e-2*k,k)
    if q>at_other_end(q): continue
    B=counts(q,n)
    if not all(0<=x<=C(n,j) for j,x in enumerate(B)): continue
    stats["valid counts up to reversal and output flip"]+=1
    g=gains(q,4)
    if not g: continue
    stats["numerically gaining"]+=1
    if not lp(q,n) or not lp(at_other_end(q),n): continue
    stats["also LP feasible at both ends"]+=1
    final.append((q,g))
print(stats)
for ent in final[:40]: print(ent)
```
