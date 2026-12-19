```python
import itertools as it
import math
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

tail = list(it.product((-1,1), repeat=2))
def canon(h):
    return h if next(x for x in h if x)>0 else tuple(-x for x in h)
def orb(h):
    return {canon((h[0],y*h[1],*(h[2+tail.index((y*i,z*j))] for i,j in tail))) for y,z in tail}

rays = set()
for typ in ("000011","001111","011112","111111","111113","111122","111223"):
    for v in set(it.permutations(map(int,typ))):
        ix = [i for i,x in enumerate(v) if x]
        for sg in it.product((-1,1), repeat=len(ix)-1):
            h = list(v)
            for i,z in zip(ix[1:],sg):
                h[i] *= z
            rays.add(tuple(h))
R = sorted({min(orb(h)) for h in rays})
S = sorted({min(orb((1,)+s)) for s in it.product((-1,1),repeat=5)})
A4 = np.array([[4*sum(abs(sum(x*y for x,y in zip(s,h))) for s in orb(t))//len(orb(t))
                for t in S] for h in R],dtype=int)
A=A4/4
def features(h):
    return (h[0],h[1],sum(h[2:]),sum(x*i for x,(i,j) in zip(h[2:],tail)),
            sum(x*j for x,(i,j) in zip(h[2:],tail)))
feat=list(map(features,R))
B2 = np.array([(20*i+16*p)**2+(15*j+9*q)**2 for i,j,p,q,t in feat])
b = np.sqrt(B2)/25
def lp(c, Aub,bub, Aeq=None,beq=None):
    con = dict(primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10)
    r=linprog(c,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=(0,None),method="highs-ds",options=con)
    if not r.success:
        raise RuntimeError(r.message)
    return r.x
p0=lp(np.zeros(len(S)),-A,-b,[np.ones(len(S))],[1])
tight=[]
for i in np.flatnonzero(A@p0-b<1e-8):
    p=lp(-A[i],-A,-b,[np.ones(len(S))],[1])
    if A[i]@p-b[i]<1e-8:
        tight.append(i)
print("forced tight ray orbits at planar a=d1=4/5, b=d2=3/5:",len(tight))
for i in tight:
    print(R[i],feat[i],F(math.isqrt(int(B2[i])),25) if math.isqrt(int(B2[i]))**2==B2[i] else ("sqrt",B2[i]),A4[i].tolist())

# For orbit pairs with opposite y, impose a common equality probability q.
# Make every other ray simultaneously slack at the base. Allow q to vary
# affinely between endpoint distributions; this can certify a neighborhood
# even where both inequivalent planar CHSH pairs are saturated.
def pair(h):
    return h[0]==h[1]==0 and sum(x!=0 for x in h)==2 and sum(x!=0 for x in h[2:4])==1 and sum(x!=0 for x in h[4:])==1
def axis(h):
    return abs(h[0])==abs(h[1])==1 and not any(h[2:])
special=[i for i,h in enumerate(R) if pair(h) or axis(h)]
other=[i for i in range(len(R)) if i not in special]
print("forced not covered by axis and opposite-y pairs:",[R[i] for i in tight if i not in special])
print("special not forced:",[R[i] for i in special if i not in tight])
q0=F(16,25)
for step in [F(1,50),F(1,100),F(1,200),F(1,500)]:
    bounds=[]
    for q in (q0-step,q0+step):
        eq=[[1]*len(S)]; rhs=[F(1)]
        for i in special:
            if not pair(R[i]):
                continue
            eq.append([F(int(k),4) for k in A4[i]])
            rhs.append(2*(q if abs(sum(R[i]))==2 else 1-q))
        E=np.array(eq,dtype=float); y=np.array(rhs,dtype=float)
        r=linprog([0]*len(S)+[-1],A_ub=np.c_[-A[other],np.ones(len(other))],b_ub=-b[other],
                  A_eq=np.c_[E,np.zeros(len(rhs))],b_eq=y,
                  bounds=[(0,None)]*len(S)+[(None,None)],method="highs-ds")
        if not r.success:
            bounds.append(r.message); continue
        # Round inside the exact affine constraints by choosing independent columns.
        import sympy as sp
        EE=sp.Matrix(eq)
        piv=list(EE.rref()[1])
        free=[j for j in range(len(S)) if j not in piv]
        rr=list(EE.T.rref()[1]); mat=EE.extract(rr,piv)
        result=None
        for den in [200,1000,10000,10**6,10**9]:
            pp=[F(round(x*den),den) for x in r.x[:-1]]
            yy=sp.Matrix([rhs[i]-sum(eq[i][j]*pp[j] for j in free) for i in rr])
            for j,v in zip(piv,mat.inv()*yy):
                pp[j]=F(v)
            if min(pp)<0 or any(sum(v*w for v,w in zip(row,pp))!=f for row,f in zip(eq,rhs)):
                continue
            dist=[sum(F(int(v),4)*w for v,w in zip(A4[i],pp)) for i in other]
            gap=min(v*v-F(int(B2[i]),625) for i,v in zip(other,dist))
            if gap>0:
                D=math.lcm(*(x.denominator for x in pp))
                result=(D,[int(x*D) for x in pp],str(gap))
                break
        bounds.append((r.x[-1],result))
    print("q endpoints",step,bounds,flush=True)
```
