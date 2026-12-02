```python
from math import comb, factorial
from fractions import Fraction
from functools import lru_cache
import numpy as np

B = 160
mask = (1 << B) - 1

@lru_cache(None)
def factors(a,L):
    return [factorial(a)*comb(j-1,a-1) for j in range(a,L+a+1)]

def child(D,T,a):
    U,V = [0]*a,[0]*a
    u=v=0
    for j,w in enumerate(factors(a,len(T)-1)):
        u += w*T[j]
        v += w*(T[j]+((D[-1]-D[j]) << B))
        U.append(u); V.append(v)
    return U,V

def walk(R,visit):
    def rec(d,e,D,T):
        if len(d)==R:
            visit(d,T)
        else:
            for a in range(1,6-e):
                U,V=child(D,T,a)
                rec(d+(a,),e+a-1,U,V)
    for a in range(1,6):
        T=[0]*a+[factorial(a)]
        rec((a,),a-1,T,T)

def dyad(a,b):
    if a>=b: return None
    q=1
    while int(a*q)+1>=b*q: q*=2
    return Fraction(int(a*q)+1,q)

# Effective ground size n'=|E\F_0| is fixed within a matroid.
# q=n'-(r-1); each profile then has m=q-excess, not independent m.
Q=[6,8,12,24,64,None]
for r in [7,8,9,10,12,15,18,21,24]:
    R=r-1; h=R//2
    lo=np.zeros((len(Q),h-1))
    hi=np.full_like(lo,np.inf)
    who={}
    @lru_cache(None)
    def matrix(e):
        L=R+e
        return np.array([[comb(q-e+j-1,j)/comb(q-e+L-1,L)
                          if q is not None else int(j==L) for j in range(L+1)]
                         for q in Q])
    def visit(d,T):
        A=np.array([[(v>>(B*i))&mask for i in range(h+1)] for v in T],float)
        for k,c in enumerate(matrix(len(T)-1-R) @ A):
            roots=np.roots(c[::-1])
            assert max(abs(roots.imag))<1e-8 and max(roots.real)<0
            roots=np.sort(-roots.real)
            for i in range(h-1):
                if roots[i]>lo[k,i]:
                    lo[k,i]=roots[i]; who[k,i,0]=d
                if roots[i+1]<hi[k,i]:
                    hi[k,i]=roots[i+1]; who[k,i,1]=d
    walk(R,visit)
    print("r",r,flush=True)
    for k,q in enumerate(Q):
        i=int(np.argmin(hi[k]/lo[k]))
        if lo[k,i]<hi[k,i]:
            print(" q",q,"worst slot",i+1,"gap ratio",round(hi[k,i]/lo[k,i],5),
                  "separator",str(dyad(lo[k,i],hi[k,i])),flush=True)
        else:
            print(" q",q,"fixed-size conflict slot",i+1,"threshold",
                  str(dyad(hi[k,i],lo[k,i])),
                  [[(j+1,a) for j,a in enumerate(who[k,i,s]) if a!=1] for s in [0,1]],
                  flush=True)
```
