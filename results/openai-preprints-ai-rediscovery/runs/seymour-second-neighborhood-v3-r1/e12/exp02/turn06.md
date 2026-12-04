```python
import numpy as np
from itertools import product
from fractions import Fraction as Q
from scipy.optimize import linprog
from collections import Counter

def signed(A):
    return A - ((A @ A > 0) & (A == 0)).astype(int)
def strong(A):
    C = (A + np.eye(len(A))) > 0
    for _ in range((len(A)-1).bit_length()):
        C = C @ C
    return C.all()
def rat(v):
    return np.array([Q(float(x)).limit_denominator(10000) for x in v],dtype=object)
def test(H,D,O):
    n=len(H)
    G=np.zeros((n+1,n+1),int)
    G[:n,:n],G[:n,n],G[n,:n]=H,D,O
    N,M=signed(H),signed(G)
    c=M[:n,n]
    I=np.eye(n,dtype=int)
    i,j=np.nonzero(H*D[:,None]*D[None,:])
    m=len(i)
    B=np.block([[N.T,np.zeros((n,m),int)],[-I,I[:,i]],[-I,I[:,j]]])
    lp=linprog(np.r_[np.zeros(n),-np.ones(m)],A_ub=B,b_ub=np.zeros(3*n),
               A_eq=np.r_[c,np.zeros(m)][None,:],b_eq=[1],method="highs")
    if not lp.success:
        return ("infeasible" if lp.status==2 else "unbounded"),None
    y,f=np.split(rat(lp.x),[n])
    z,a,b=np.split(-rat(lp.ineqlin.marginals),[n,2*n])
    lam=-rat(lp.eqlin.marginals)[0]
    assert all(y>=0) and all(f>=0) and all(N.T@y<=0) and c@y==1
    assert all(I[:,i]@f<=y) and all(I[:,j]@f<=y)
    assert all(z>=0) and all(a>=0) and all(b>=0)
    assert all(N@z+lam*c >= a+b) and all(a[i]+b[j]>=1)
    assert lam==sum(f)
    return lam,(G,M,N,c,y,[(int(u),int(v),t) for u,v,t in zip(i,j,f) if t],z,a,b)

# Order: a,b,c,k,p,s. The root d is appended last.
H=np.zeros((6,6),int)
for u,v in [(0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(0,5),(1,5)]:
    H[u,v]=1
D=np.array([0,1,1,1,0,1])
O=np.array([1,0,0,0,0,0])
lam,(G,M,N,c,y,f,z,a,b)=test(H,D,O)
assert strong(G) and lam==Q(1,2)
assert np.array_equal(c,[-1,1,1,1,-1,1])
# Hand certificates independent of optimizer's choices.
def vec(xs):
    return np.array([Q(t) for t in xs],dtype=object)
v=vec([1,1,1,1,0,0])/2
u=vec([0,0,0,0,0,1])/2
tail=vec([0,1,0,0,0,0])
assert c@v==1 and all(v@N<=0) and v[1]==v[2]==lam and H[1,2]
assert all(N@u+lam*c>=tail)
assert all(tail[i]>=1 for i,j in zip(*np.nonzero(H*D[:,None]*D[None,:])))
print("Joint optimum:",lam,"; all internal arcs:",list(zip(*np.nonzero(H*D[:,None]*D[None,:]))))
print("N rows:",N.tolist())
print("N z + lambda c =",list(map(str,N@u+lam*c)))
for mind in [False,True]:
    A=M[:6] if not mind else np.column_stack((M[:6,:6],M[:6].sum(axis=1)))
    lp=linprog(np.ones(7),A_ub=-A,b_ub=-np.ones(6),
               bounds=[(1,None)]*7 if not mind else [(0,None)]*6+[(1,None)],method="highs")
    if lp.success:
        w=rat(lp.x)
        if mind: w[:6]+=w[-1]
        assert min(w)>0 and min(M[:6]@w)>=1
        print("partial strict, root minimum required?",mind,"weights",list(map(str,w)),
              "gaps",list(map(str,M@w)))
    else:
        print("partial strict, root minimum required?",mind,"LP status",lp.status)

# Complete the example by adding arbitrary arcs OUT OF the former sink s.
# Only additions preserving orientation, with all other arcs and root fixed.
avail=[j for j in range(5) if H[j,5]==0]
for bits in product(range(2),repeat=len(avail)):
    H1=H.copy()
    H1[5,avail]=bits
    result,_=test(H1,D,O)
    print("added successors of s",np.flatnonzero(H1[5]).tolist(),
          "H strong?",bool(strong(H1)),"joint optimum/status",result)
```
