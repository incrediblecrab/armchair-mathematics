```python
import tempfile, os
lib = r'''
from itertools import permutations
from collections import defaultdict, Counter
from math import comb, gcd
import numpy as np
import sympy as sp
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
P=[(a,b,30-a-b) for a in range(11) for b in range(a,(30-a)//2+1)
   if (b-a)%3==(30-2*a-b)%3==0]
const=(0,0,30)
P=[const]+[p for p in P if p!=const]
i2,i3,it=map(P.index,[(1,1,28),(0,3,27),(0,15,15)])
v=[comb(30,a)*comb(30-a,b) for a,b,c in P]
def column(p):
    f={(0,0):(1,0)}
    for j,n in enumerate(p):
        for _ in range(n):
            g=defaultdict(lambda:[0,0])
            for (b,c),(u,w) in f.items():
                z=((u,w),(-w,u-w),(w-u,-u))
                for key,(s,t) in (((b,c),z[0]),((b+1,c),z[j]),((b,c+1),z[-j])):
                    g[key][0]+=s
                    g[key][1]+=t
            f=g
    return [2*f[b,c][0]-f[b,c][1] for a,b,c in P]
M=sp.Matrix([v]+[column(p) for p in P[1:]]).T
assert M.shape==(36,36) and column(const)==[2*x for x in v]
def lll(B):
    return B.lll(delta=sp.Rational(3,4))
def divlattice(d):
    B=sp.eye(len(P))
    ranks=[]
    for j in range(d):
        Z=M*B.T
        assert all(x%3**j==0 for x in Z)
        A=np.array([int(x//3**j%3) for x in Z],dtype=np.int32).reshape(Z.shape)
        piv=[]
        for k in range(A.shape[1]):
            r=len(piv)
            ii=np.flatnonzero(A[r:,k])
            if not len(ii): continue
            p=r+ii[0]
            A[[r,p]]=A[[p,r]]
            A[r]=(A[r]*A[r,k])%3
            fac=A[:,k].copy()
            fac[r]=0
            A=(A-fac[:,None]*A[r])%3
            piv.append(k)
        K=sp.eye(len(P))
        for i,k in enumerate(piv):
            K[k,k]=3
            for u in range(len(P)):
                if u not in piv:
                    z=int(-A[i,u])%3
                    K[u,k]=z if z<2 else -1
        B=lll(K*B)
        ranks.append(len(piv))
    assert all(x%3**d==0 for x in M*B.T)
    return B,ranks
def slice_lattice(B,row):
    h=list(B*row.T)
    live=[i for i,x in enumerate(h) if x]
    if not live: return B
    while len(live)>1:
        k=min(live,key=lambda i:abs(h[i]))
        for i in live:
            if i==k: continue
            z=(2*h[i]+h[k])//(2*h[k])
            if z:
                B[i,:]=B.row(i)-z*B.row(k)
                h[i]-=z*h[k]
        live=[i for i in live if h[i]]
    k=live[0]
    return lll(B[:k,:].col_join(B[k+1:,:]))
def fiber(B,d,u,w):
    q=3**d
    for i,val in [(0,1),(i2,u),(i3,w),(it,0)]:
        row=M.row(i).copy()
        row[0]-=q*val
        B=slice_lattice(B.copy(),row)
    # Affine slice x[0]=1. Reduce first column to its gcd by row operations.
    h=list(B[:,0]); live=[i for i,x in enumerate(h) if x]
    if not live: return None
    while len(live)>1:
        k=min(live,key=lambda i:abs(h[i]))
        for i in live:
            if i==k: continue
            z=(2*h[i]+h[k])//(2*h[k])
            B[i,:]=B.row(i)-z*B.row(k)
            h[i]-=z*h[k]
        live=[i for i in live if h[i]]
    k=live[0]
    if abs(h[k])!=1: return None
    x=B.row(k)*h[k]
    L=lll(B[:k,:].col_join(B[k+1:,:]))
    # Bring the affine origin close to the ordinary Euclidean origin.
    z=np.rint(np.linalg.lstsq(np.array(L.T,float),np.array(x.T,float),rcond=None)[0])
    x=x-sp.Matrix(z.astype(int).T)*L
    return x,L
def findpoint(d,u,w,F,seconds=15):
    if F is None: return 'empty congruence fiber',None
    q=3**d
    x,L=F
    y=M*x.T/q
    D=M*L.T/q
    assert all(a.is_Integer for a in list(y)+list(D))
    # Integer moves preserve all dual divisibilities as well as the four exact equalities.
    A=L.T.col_join(D)
    b=(-x.T).col_join(-y)
    ids=[i for i in range(A.rows) if any(A.row(i))]
    assert all(b[i]<=0 for i in range(A.rows) if i not in ids)
    A=np.array(A[ids,:],float)
    b=np.array([float(b[i]) for i in ids])
    scale=np.amax(abs(A),axis=1)
    A/=scale[:,None]; b/=scale
    res=milp(np.zeros(L.rows),integrality=np.ones(L.rows),
             bounds=Bounds(-np.inf,np.inf),constraints=LinearConstraint(A,b,np.inf),
             options={'time_limit':seconds,'mip_rel_gap':0.0})
    if res.x is None: return (res.message,None)
    h=x+sp.Matrix([[int(round(a)) for a in res.x]])*L
    dual=(M*h.T)/q
    if not (h[0]==1 and min(h)>=0 and min(dual)>=0 and all(a.is_Integer for a in dual)
            and [dual[i] for i in [0,i2,i3,it]]==[1,u,w,0]):
        return ('failed exact verification',None)
    return 'exact witness',[int(j) for j in h]
'''
fd,path=tempfile.mkstemp(prefix="ternary_cwe_",suffix=".py")
with os.fdopen(fd,"w") as f: f.write(lib)
print("helper:",path,flush=True)
exec(lib)
B,ranks=divlattice(7)
print("ranks of successive mod-3 integrality constraints:",ranks,flush=True)
for u,w in [(0,0),(2,0),(10,0),(110,165),(30,10)]:
    F=fiber(B,7,u,w)
    print("case",u,w,"lattice",None if F is None else F[1].shape,flush=True)
    s,h=findpoint(7,u,w,F,20)
    print(s,h,flush=True)
    if h is not None:
        print("ordered dual coefficients:",list(M*sp.Matrix(h)/2187),flush=True)
```

