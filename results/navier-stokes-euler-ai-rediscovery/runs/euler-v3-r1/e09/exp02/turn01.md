```python
from fractions import Fraction as Q
from math import comb
from collections import defaultdict

K = ((1,0,0),(0,2,0),(0,0,3))
Z = (Q(0),)*3
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def proj(k,v):
    s = Q(dot(k,v),dot(k,k)) if any(k) else 0
    return tuple(x-s*y for x,y in zip(v,k))

# Fourier convention u_hat(k) = -i f(k). D[n] stores time derivatives, not Taylor coefficients.
def jets(A,N):
    F = {}
    for k,a in zip(K,A):
        if any(a):
            for e in (1,-1):
                F[tuple(e*x for x in k)] = tuple(Q(e*x,2) for x in a)
    D=[F]
    for n in range(N):
        acc = defaultdict(lambda: [Q(0)]*3)
        for j in range(n+1):
            for l,b in D[j].items():
                for m,c in D[n-j].items():
                    k=tuple(x+y for x,y in zip(l,m))
                    s=-comb(n,j)*dot(b,k)
                    if s:
                        v=acc[k]
                        for h in range(3): v[h]+=s*c[h]
        D.append({k:w for k,v in acc.items() if any(w:=proj(k,v))})
    return D

def doubled(F):
    return [tuple(2*x for x in F.get(tuple(2*y for y in k),Z)) for k in K]
def grad(F,i,j): return sum(k[j]*v[i] for k,v in F.items())
def fmt(v): return tuple(str(x) for x in v)
A=((0,1,0),(1,0,1),(1,0,0))
for n,F in enumerate(jets(A,3)):
    print("order",n,"nonzero modes",len(F),"doubled sine amplitudes",list(map(fmt,doubled(F))),
          "full d_1 u_3",grad(F,2,0))

# Probe both possible passive inputs in each two-carrier interaction.
for i in range(3):
    for j in range(3):
        if j==i: continue
        h=3-i-j
        row=[]
        for passive in (i,j):
            A=[[0]*3 for _ in K]
            A[i][j]=A[j][i]=A[passive][h]=1
            d=doubled(jets(A,3)[3])[i]
            row.append(fmt(d))
        print("target",i+1,"partner",j+1,"passive on target/partner:",row)
```
