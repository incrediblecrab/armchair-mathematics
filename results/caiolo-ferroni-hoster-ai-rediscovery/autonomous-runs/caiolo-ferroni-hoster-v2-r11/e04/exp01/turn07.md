```python
from itertools import product, combinations_with_replacement, accumulate
from collections import Counter
from fractions import Fraction
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

# For ALL spanning restrictions of PG(3,3), bound cone gamma at a cut
# using the plane intersection profiles and the four planes on each line.
P = [p for p in product(range(3),repeat=3) if next((x for x in p if x),0)==1]
lines = [sum(1<<j for j,p in enumerate(P) if sum(a*b for a,b in zip(p,u))%3==0)
         for u in P]
profiles = set()
for X in range(1<<13):
    occ = [(M&X).bit_count() for M in lines]
    profiles.add((X.bit_count(),tuple(occ.count(a) for a in range(5))))
profiles = sorted(profiles)
assert len(P)==len(lines)==13
print("distinct ternary plane profiles:",len(profiles),flush=True)

def gamma(f):
    r=4
    G=[[0]*5 for _ in range(3)]
    for T in (0,1,2,4,5):
        D=15^T
        I=D
        while True:
            ends=[0]+[k for k in range(1,5) if I>>(k-1)&1]+[5]
            ds=[b-a for a,b in zip(ends,ends[1:])]
            for j,start in enumerate(ends[:-1]):
                e=ds[:]
                e[j]-=1
                K=sum(1<<(k-1) for k in list(accumulate(d for d in e if d))[:-1])
                G[T.bit_count()][start]+=(-1)**((D^I).bit_count())*f[K]
            if not I: break
            I=(I-1)&D
    return tuple(tuple(sum(comb(k,j)*3**(k-j)*p[k] for k in range(j,5)) for j in range(5))
                 for p in G)

# 520 clears all plane normalization denominators 40,13,4.
def local(n,e):
    l=sum(e[2:])
    u=sum(a*e[a] for a in range(2,5))
    spans=int(n>=3 and max(i for i,v in enumerate(e) if v)<n)
    return gamma([13,40*n,130*l,130*u,520*spans,520*spans*n,520*spans*l,520*spans*u])

def model(N):
    pp=[(n,e) for n,e in profiles if N-27<=n<N and all(a<=N-2 or not v for a,v in enumerate(e))]
    yy=[(a,b) for a in range(5) if a<=N-2
        for b in combinations_with_replacement(range(10),4) if sum(b)==N-a and a+max(b)<N]
    keys=sorted({(a,n) for n,e in pp for a,v in enumerate(e) if v} |
                {(a,a+w) for a,b in yy for w in b})
    m=len(pp)+len(yy)
    A=np.zeros((7+len(keys),m),dtype=np.int64)
    idx={key:i+7 for i,key in enumerate(keys)}
    for j,(n,e) in enumerate(pp):
        A[0,j]=1
        A[2,j]=n
        A[5,j]=comb(n,2)
        A[6,j]=comb(n,3)
        for a,v in enumerate(e):
            if v: A[idx[a,n],j]=v
    for j,(a,b) in enumerate(yy,len(pp)):
        A[1,j]=1
        A[3,j]=a
        A[4,j]=comb(a,2)
        A[6,j]=-3*comb(a,3)
        for w in b: A[idx[a,a+w],j]-=1
    B=np.array([40,130,13*N,13*N,comb(N,2),4*comb(N,2),comb(N,3)]+[0]*len(keys),dtype=np.int64)
    return A,B,len(pp),[local(n,e) for n,e in pp]

def prove(A,S,B,n,c):
    # Floating LP only suggests a dual. Round it and repair feasibility
    # using the plane/line count rows, then certify with Python integers.
    result=linprog(-c,A_eq=S,b_eq=B,bounds=(0,None),method='highs')
    assert result.success, result.message
    if -result.fun>1e-5: return None
    scale=1<<22
    y=[round(-float(v)*scale) for v in result.eqlin.marginals]
    rem=[scale*int(u)-sum(int(A[i,j])*y[i] for i in np.flatnonzero(A[:,j]))
         for j,u in enumerate(c)]
    y[0]+=max(rem[:n])
    y[1]+=max(rem[n:])
    z=sum(int(b)*v for b,v in zip(B,y))
    assert all(sum(int(A[i,j])*y[i] for i in np.flatnonzero(A[:,j]))>=scale*int(u)
               for j,u in enumerate(c))
    return Fraction(z,scale)

cuts=[Fraction(-1),Fraction(-3,2),Fraction(-2),Fraction(-3,4),Fraction(-5,4),
      Fraction(-7,4),Fraction(-1,2),Fraction(-5,2)]
success={}
fail=[]
maxbound=None
for N in range(4,41):
    A,B,n,gs=model(N)
    S=csc_matrix(A)
    for t in cuts:
        a,b=t.numerator,t.denominator
        bounds=[]
        for j in (0,4,1,2,3):
            c=np.array([b*b*G[0][j]+a*b*G[1][j]+a*a*G[2][j] for G in gs]+
                       [0]*(A.shape[1]-n),dtype=np.int64)
            z=prove(A,S,B,n,c)
            if z is None or z>0 or (j in (0,4) and z==0): break
            bounds.append(z/(520*b*b))
        if len(bounds)==5:
            success[N]=(str(t),bounds)
            v=max(bounds)
            maxbound=v if maxbound is None else max(v,maxbound)
            break
    else:
        fail.append(N)
print("certified point counts by cut",
      {str(t):[N for N,(u,_) in success.items() if u==str(t)] for t in cuts})
print("uncertified N",fail,"largest certified upper bound on a coefficient of G(t,3+y)",maxbound)
for N in (4,8,12,16,24,32,40):
    if N in success: print("N",N,"cut and exact upper bounds in powers 0,4,1,2,3:",success[N])
```
