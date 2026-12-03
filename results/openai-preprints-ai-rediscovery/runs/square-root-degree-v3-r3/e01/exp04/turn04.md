```python
from math import comb
from itertools import product
from functools import lru_cache
from collections import Counter
import sympy as S
import numpy as np
from scipy.optimize import linprog

# A degree-four gate has at most 4*2^3 relevant inputs; pad to 32.
n,d=32,4
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
cap=[C(n,j) for j in range(n+1)]
m=[[C(n-i,j-i) for i in range(5)] for j in range(n+1)]
def rev(q):
    e=sum(q)
    return (0,)+tuple((1-2*e)*(-1)**i*sum(C(j,i)*q[j] for j in range(i,5)) for i in range(1,5))

x=S.symbols("x")
X=S.Poly(x,x,domain=S.QQ)
def gains(q):
    Q=S.Poly.from_list(q[::-1],x,domain=S.QQ)
    D=Q.diff()
    G=D*D-4
    out=[]
    for flip in (False,True):
        F=(1-Q if flip else Q)-X
        for fac in (X,X-1):
            while F.eval(int(fac==X-1))==0:
                F=F.exquo(fac)
        if F.degree()==0: continue
        F=F.sqf_part()
        F=F.exquo(F.gcd(G))
        for (u,v),_ in F.intervals(inf=0,sup=1,eps=S.Rational(1,100)):
            # Use an exact interval bound on D, refining only as needed.
            while True:
                L=U=0
                for i in range(1,5):
                    a=i*q[i]*u**(i-1); b=i*q[i]*v**(i-1)
                    L+=min(a,b); U+=max(a,b)
                if L>2 or U < -2:
                    out.append((flip,str(u),str(v)))
                    break
                if -2<=L and U<=2: break
                u,v=F.refine_root(u,v,steps=4)
    return out

@lru_cache(None)
def constraints(a):
    b=n-a
    terms=[(s,t) for s in range(a+1) for t in range(b+1) if s+t<=4]
    cells=list(product(range(a+1),range(b+1)))
    M=np.array([[C(i,s)*C(j,t)/(C(a,s)*C(b,t)) for s,t in terms] for i,j in cells])
    E=[[int(s+t==k) for s,t in terms] for k in range(5)]
    E.append([int((s,t)==(1,0)) for s,t in terms])
    return np.vstack((M,-M)),np.r_[np.ones(len(M)),np.zeros(len(M))],np.array(E)
def lp(q):
    M,b,E=constraints(q[1])
    res=linprog(np.zeros(E.shape[1]),A_ub=M,b_ub=b,A_eq=E,b_eq=q+(q[1],),
                bounds=(None,None),method="highs")
    assert res.status in (0,2),res.message
    return res.success

stats=Counter()
stages=[[],[],[]]
for a,e,v in product(range(33),(0,1),range(33)):
    b=(2*e-1)*v
    base=(0,a,3*e-2*a-b,b+a-2*e,0)
    # |k|<=64 from the leading coefficient extremum of T_4(2p-1).
    low,high=-64,64
    for j,row in enumerate(m):
        z=sum(t*w for t,w in zip(base,row))
        h=row[2]-2*row[3]+row[4]
        if h:
            low=max(low,-(z//h))
            high=min(high,(cap[j]-z)//h)
        elif not 0<=z<=cap[j]:
            low,high=1,0
            break
    for k in range(low,high+1):
        q=(0,a,base[2]+k,base[3]-2*k,k)
        if not k or q>rev(q): continue
        stats["count-feasible"]+=1
        g=gains(q)
        if not g: continue
        stats["exactly gaining"]+=1
        # The multilinear Fourier coefficients of a 0/1 gate of
        # degree <=4 are multiples of 1/16. Apply integer Parseval.
        w=[sum((-1)**j*C(i,j)*2**(4-i)*q[i] for i in range(j,5)) for j in range(5)]
        bound=w[0]*(16-w[0])
        if sum(map(abs,w[1:]))>bound:
            stages[0].append(q); continue
        stats["integer Parseval feasible"]+=1
        if not lp(q) or not lp(rev(q)):
            stages[1].append(q); continue
        stats["LP feasible at both ends"]+=1
        stages[2].append((q,g,w))
print(stats)
for i,L in enumerate(stages):
    print("stage",i,"count",len(L),"first entries",L[:35])
```
