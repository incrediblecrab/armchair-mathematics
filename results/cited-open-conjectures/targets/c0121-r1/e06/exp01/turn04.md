```python
from math import comb
from fractions import Fraction
from itertools import combinations
from functools import lru_cache
from collections import Counter
import sympy as sp

T=((0,2),(2,4),(4,6),(6,8),(8,10),(0,10),(0,4),(4,8),(0,8))
E=T+((0,1),)
edges=set(E)|{tuple(sorted((i,(i+1)%12))) for i in range(12)}
B=sp.zeros(10)
for i,j,k in combinations(range(12),3):
    s=((i,j),(j,k),(i,k))
    if all(a in edges for a in s):
        for a,b in zip(s,s[1:]+s[:1]):
            if a in E and b in E:
                x,y=E.index(a),E.index(b)
                B[x,y]+=1; B[y,x]-=1
D=B[:,:9]
assert D*sp.ones(9,1)==sp.Matrix([0]*9+[-1])
def base(P):
    a,b,c,d,e,f=P
    return (0,-a,0,-b,0,-c,-d,-e,-f,c+d+f)
def cap(P):
    a=P[:3]; b=P[3:]
    return tuple(v for i in range(3) for v in (a[i-1]+b[i-1]+b[i],a[i]))+tuple(
        a[i-1]+a[i]+b[i-1]+b[i] for i in range(3))
def plus(a,b): return tuple(x+y for x,y in zip(a,b))
def scale(a,r): return tuple(x*r for x in a)
@lru_cache(maxsize=16384)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def coeff(P,H):
    a=P[:3]; b=P[3:]
    l=H[1:6:2]; e=H[:6:2]; h=H[6:]
    outer=1
    W=[]
    for i in range(3):
        outer*=C(a[i],l[i])
        if not outer or not 0<=e[i]<=h[i]: return 0
        # s counts first central steps; j counts those made by A rather than B.
        W.append([(s,v) for s in range(min(l[i]+b[i],h[i])+1)
                  if (v:=sum(C(l[i],j)*C(b[i],s-j)*C(h[i]-j,e[i])
                             for j in range(max(0,s-b[i]),min(l[i],s,h[i]-e[i])+1)))])
        if not W[-1]: return 0
    # Of the s_i first steps, h_{i+1}-s_{i+1} continue to a second step.
    a01={(s,t):C(s,h[1]-t) for s,_ in W[0] for t,_ in W[1]}
    a12={(s,t):C(s,h[2]-t) for s,_ in W[1] for t,_ in W[2]}
    a20={(s,t):C(s,h[0]-t) for s,_ in W[2] for t,_ in W[0]}
    total=0
    for s,x in W[0]:
        for t,y in W[1]:
            if (v:=a01[s,t]):
                total+=x*y*v*sum(z*a12[t,u]*a20[u,s] for u,z in W[2])
    return outer*total

def fullrow(P,U):
    low=max(-x for x in U); high=min(y-x for x,y in zip(U,cap(P)))
    q=base(P)[9]-U[0]-high
    R=[coeff(P,tuple(x+t for x in U)) for t in range(high,low-1,-1)]
    while R and not R[-1]: R.pop()
    while R and not R[0]: R.pop(0); q+=1
    return q,tuple(R)
def oldexp(P,U):
    return plus(base(P)[:9],map(int,D[:9,:]*sp.Matrix(U)))
P0=(3,2,2,0,0,1)
alpha0=(-1,)*8+(0,)
rr=list(D.T.rref()[1])
delta=sp.Matrix(plus(alpha0+(base(P0)[9],),scale(base(P0),-1)))
u=D[rr,:].inv()*delta[rr,:]
assert D*u==delta and all(v.is_Integer for v in u)
U0=tuple(map(int,u))
assert fullrow(P0,U0)==(1,(12,216,3))
print("reference height at q=base_z:",U0,flush=True)

def examine(P,U):
    q,R=fullrow(P,U)
    if 0 in R or any(y*y<x*z for x,y,z in zip(R,R[1:],R[2:])):
        raise SystemExit(("FAIL",P,oldexp(P,U),q,R))
    if len(R)<3: return None
    r,j=min((Fraction(R[j]**2,R[j-1]*R[j+1]),j) for j in range(1,len(R)-1))
    return r,(P,U,q,R,j+q)
def display(w,full=False):
    r,(P,U,q,R,j)=w
    mid=j-q
    if full:
        print("P",P,"alpha",oldexp(P,U),"qmin",q,"row",R,"center",j,"ratio",r,flush=True)
    else:
        print("P",P,"q-range",(q,q+len(R)-1),"center",j,"ratio",r,flush=True)

for m in (1,2,3,4,6,8,12,16,24,32):
    display(examine(scale(P0,m),scale(U0,m)),m<=2)

for m in (2,4,6,8):
    # Add extra copies of each of the six factors, and perturb each old height.
    count=Counter(); best=None
    for f in range(6):
        for copies in (1,m):
            P=list(scale(P0,m)); P[f]+=copies; P=tuple(P)
            for i,step in [(0,0)]+[(i,s) for i in range(9) for s in (-1,1)]:
                U=list(scale(U0,m)); U[i]+=step; U=tuple(U)
                ans=examine(P,U)
                count['rows']+=1
                if ans:
                    count['interior inequalities']+=len(ans[1][3])-2
                    if best is None or ans[0]<best[0]: best=ans
    print("perturbations, multiplier",m,dict(count),flush=True)
    if best: display(best,True)
```
