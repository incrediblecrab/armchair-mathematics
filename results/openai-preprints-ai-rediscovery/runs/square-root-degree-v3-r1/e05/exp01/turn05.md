```python
from math import comb, gcd, lcm
from itertools import product, combinations_with_replacement as cwr
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

def ch(n,k): return comb(n,k) if 0<=k<=n else 0
def K(n,j,k): return sum((-1)**s*ch(j,s)*ch(n-j,k-s) for s in range(k+1))
N=[0,6,33,58,26,100,687,1716]
N += [ch(14,k)-N[14-k] for k in range(8,15)]
def extend(r,H,coeff):
    full=(1<<r)-1; z=[0]*r; H={**H,full:z}
    for k in range(15-r):
        D=sum(v*K(14-r,d-r,k) for d,v in coeff)
        if (D*(1<<r))%32:return
        rhs=-(D*(1<<r)//32)
        for mask in range(full):
            t=mask.bit_count()
            rhs-=(-1)**t*sum(ch(t,b)*H[mask][k+b] for b in range(t+1))
        z.append((-1)**r*rhs-sum(ch(r,b)*z[k+b] for b in range(r)))
        l=k+r
        for b in range(full+1):
            c=sum((-1)**((u^b).bit_count())*H[u][l] for u in range(full+1) if u&b==b)
            if not 0<=c<=ch(14-r,l-b.bit_count()):return
    return tuple(z)
T=[]; H=[]
# Full defect 20 gives at most 10 excess units above/below preferred endpoints.
for A,B,t in product(range(-2,8),range(-89,11),range(2)):
    if (A-2)*(A-3)>20:continue
    C=16*t-A-B
    z=extend(1,{0:N},[(1,A),(3,B),(5,C)])
    if z:T.append((A,B,C,t));H.append(z)
P=[]; by={}
for i,j in cwr(range(len(T)),2):
    by[i,j]=[]
    for b,e in product(range(-22,11),range(2)):
        c=8*(T[i][3]+T[j][3]-e)-b
        z=extend(2,{0:N,1:H[i],2:H[j]},[(3,b),(5,c)])
        if z:
            by[i,j].append(len(P));P.append((i,j,b,c,z))
print("type lists",len(T),len(P),flush=True)

# For each rejected convex-hull membership produce a strict integer separator
# and verify it on every column. No infeasibility decision is trusted to floats.
def sep(cols,target,num):
    cols=sorted(set(cols))
    if not cols:return 'empty'
    M=np.array([[num*v-w for v,w in zip(x,target)] for x in cols],dtype=float)
    d=len(target)
    res=linprog(np.ones(2*d),A_ub=np.hstack((M,-M)),b_ub=-np.ones(len(cols)),
                method='highs')
    if not res.success:return None
    for scale in [24,120,1000,100000,10000000]:
        v=[Fraction(float(x)).limit_denominator(scale) for x in res.x[:d]-res.x[d:]]
        den=lcm(*(x.denominator for x in v)); u=[int(x*den) for x in v]
        g=gcd(*u)
        if not g:continue
        u=tuple(x//g for x in u)
        def dot(y):return sum(a*b for a,b in zip(u,y))
        if num*max(map(dot,cols))<dot(target):return u
    raise ArithmeticError
alive=set(range(len(T)))
while True:
    rm={}
    for i in sorted(alive):
        A,B,C,t=T[i]
        cols=[(T[j][3],T[j][0],T[j][1],P[p][2],P[p][4][2])
              for j in alive for p in by[min(i,j),max(i,j)]]
        v=sep(cols,(6-t,36-A,-240-B,2*B,H[i][2]),13)
        if v is not None:rm[i]=v
    print("verified root cuts",rm,flush=True)
    if not rm:break
    alive-=rm.keys()
print("alive",[(i,T[i]) for i in sorted(alive)])
Ms=[]
for I in cwr(sorted(alive),14):
    if (sum(T[i][3] for i in I),sum(T[i][0] for i in I),sum(T[i][1] for i in I))==(6,36,-240):Ms.append(Counter(I))
print("multisets",Ms,flush=True)
for M in Ms:
    pairs={p for p,(i,j,*_) in enumerate(P) if M[i] and M[j]>(j==i)}
    triples=[]
    for i,j,k in cwr(sorted(M),3):
        if Counter((i,j,k))-M:continue
        for p,q,r in product(by[i,j],by[i,k],by[j,k]):
            U={0:N,1:H[i],2:H[j],4:H[k],3:P[p][4],5:P[q][4],6:P[r][4]}
            s=sum(T[t][3] for t in (i,j,k))-sum(U[x][2] for x in (3,5,6))
            for a,w in product(range(-5,5),range(2)):
                c=4*(s+w)-a
                z=extend(3,U,[(3,a),(5,c)])
                if z:triples.append(((p,q,r),(k,j,i),a,c,z))
    print("triples",len(triples),flush=True)
    while True:
        rm={}
        for p in sorted(pairs):
            i,j,b,c,z=P[p]
            opts=[(t,a,v,h) for ps,ts,a,v,h in triples if set(ps)<=pairs
                  for s,t in zip(ps,ts) if s==p]
            residual=M.copy();residual.subtract((i,j))
            if any(not any(t==k for t,*_ in opts) for k,n in residual.items() if n):
                rm[p]='missing third type';continue
            if residual:
                # The sum of the 12 individual cubic coefficients has to be b.
                lower=sum(n*min(a for t,a,*_ in opts if t==k) for k,n in residual.items() if n)
                upper=sum(n*max(a for t,a,*_ in opts if t==k) for k,n in residual.items() if n)
                if not lower<=b<=upper:rm[p]=(b,lower,upper);continue
            cols=[tuple(int(t==k) for k in M)+(a,v) for t,a,v,h in opts]
            v=sep(cols,tuple(residual[k] for k in M)+(b,3*c),12)
            if v is not None:rm[p]=v
        print("pair cuts",[(P[p][:4],s) for p,s in rm.items()],flush=True)
        if not rm:break
        pairs-=rm.keys()
    print("surviving edges",[P[p][:4] for p in sorted(pairs)])
```
