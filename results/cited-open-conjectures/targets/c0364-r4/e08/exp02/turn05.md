```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction
from math import lcm
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Does an arbitrary z>x witness force the particular doubled plant?
# A missing plant must violate a Horn inequality for its rank-7 reduction.
# Test each possible violated inequality even allowing nonintegral boundaries,
# but round its RHS using the fact that the boundary of interest is integral.
@lru_cache(None)
def lrpos(a,b,d):
    if sum(a)+sum(b)!=sum(d) or any(x>y for x,y in zip(a,d)): return False
    cells=[(i,j) for i in range(len(d)) for j in range(d[i]-1,a[i]-1,-1)]
    tab={}; used=[0]*len(b)
    def visit(h):
        if h==len(cells): return True
        i,j=cells[h]
        for x in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(b)-1)+1):
            if used[x]==b[x] or (x and used[x]==used[x-1]): continue
            used[x]+=1;tab[i,j]=x
            ok=visit(h+1)
            used[x]-=1;del tab[i,j]
            if ok:return True
        return False
    return visit(0)

horn=[]
for n in range(1,7):
    shapes=[(s,tuple(s[i]-i for i in reversed(range(n)))) for s in combinations(range(7),n)]
    for I,a in shapes:
        for J,b in shapes:
            for K,d in shapes:
                if lrpos(a,b,d):horn.append((I,J,K))

# 36 tableau multiplicities followed by 5 freely variable tail gaps.
eye=np.eye(41,dtype=np.int64); zero=eye[0]*0
pairs=[(i,j) for i in range(8) for j in range(i+1)]
A=dict(zip(pairs,eye))
def S(seq):return sum(seq,zero.copy())
r=[S(A[i,j] for j in range(i+1)) for i in range(8)]
mu=[S(A[i,j] for i in range(j,8)) for j in range(8)]
s=r[2];t=r[0];g=[s,s,*eye[36:]]
E=np.array([r[1]-t,mu[7]])
U=[-v for v in eye]
for i in range(1,8):
    U.extend([r[i]-r[i-1]-g[i-1],g[i-1]-r[i]])
    for j in range(i+1):
        U.append(S(A[i,k] for k in range(j+1))-S(A[i-1,k] for k in range(j))-g[i-1])
    for j in range(1,i+1):
        U.append(S(A[h,j] for h in range(j,i+1))-S(A[h,j-1] for h in range(j-1,i)))
U.extend([2*s-t,t+s-mu[1]])
obj=A[2,1]-A[1,0]
ell=[S(g[2:]),*(S(g[i+1:]) for i in range(1,7))]
nu0=[ell[i]+(t if i<2 else r[i+1]) for i in range(7)]
tests=[]
for I,J,K in horn:
    q=sum(i<2 for i in K)
    H=S(ell[i] for i in I)+S(mu[j] for j in J)-S(nu0[k] for k in K)
    # Failure after adding s/2 to each of nu0[0:2]; at s=1, H is integral.
    tests.append(H-((q+1)//2-1)*s)

def exact(v):
    rats=[Fraction(float(x)).limit_denominator(10000) for x in v]
    d=lcm(*(q.denominator for q in rats));assert d<=10**7
    return np.array([int(x*d) for x in rats],dtype=np.int64),d
def sweep(ids,box):
    constraints=U.copy()
    if box:
        constraints += [t-6*s]+[s-v for v in r[3:]]+[v-4*s for v in r[3:]]
    constraints.extend([s,zero])
    C=np.array(constraints)
    b=np.zeros(len(C),dtype=np.int64);b[-2]=1
    pos=[];hist=Counter()
    for idx in ids:
        C[-1]=tests[idx]
        lp=linprog(-obj,A_ub=C,b_ub=b,A_eq=E,b_eq=[0,0],bounds=(None,None),method="highs-ds")
        assert lp.success,lp.message  # origin is always feasible
        if lp.fun < -1e-8:
            x,d=exact(lp.x)
            assert np.all(C@x<=d*b) and not np.any(E@x) and obj@x>0
            pos.append(idx)
            hist[(len(horn[idx][0]),sum(k<2 for k in horn[idx][2]))]+=1
            if len(pos)<=3:
                scale=int(s@x)
                print("possible violation I,J,K (zero-based)",horn[idx],
                      "row lengths, gaps, content numerators",
                      [int(v@x) for v in r],[int(v@x) for v in g],[int(v@x) for v in mu],
                      "denominator",scale,"z-x",str(Fraction(int(obj@x),scale)),flush=True)
        else:
            y,d=exact(np.r_[-lp.ineqlin.marginals,-lp.eqlin.marginals])
            p,h=np.split(y,[len(C)])
            assert np.all(p>=0) and p@b==0 and np.array_equal(p@C+h@E,d*obj)
    print("box",box,"Horn cases",len(ids),"exact dual exclusions",len(ids)-len(pos),
          "remaining",len(pos),"by (subset size, top rows in K)",sorted(hist.items()),flush=True)
    return pos

print("Horn inequalities",len(horn),flush=True)
possible=sweep(range(len(horn)),False)
if possible:sweep(possible,True)
```
