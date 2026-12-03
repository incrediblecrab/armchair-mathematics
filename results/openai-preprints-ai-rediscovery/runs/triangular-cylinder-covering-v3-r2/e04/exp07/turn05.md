```python
import itertools as it
import numpy as np
from fractions import Fraction as Q
from math import gcd,lcm
from functools import reduce
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Independently enumerate arrangement vertices modulo Z^3 using adjugates.
N=12; H=N//2
basis=np.array([[1,0,0],[0,1,0],[0,0,1],[-1,-1,-1]])
normals=list(basis)
for a,b in it.combinations(basis,2): normals.extend([a+b,a-b])
def residues():
    R=set(); den=set()
    for a,b,c in it.combinations(normals,3):
        adj=np.array([np.cross(b,c),np.cross(c,a),np.cross(a,b)])
        d=int(a@adj[0])
        if not d: continue
        den.add(abs(d))
        # Image of Z^3 under inverse of the normal matrix modulo Z^3.
        for v in it.product(range(abs(d)),repeat=3):
            w=(np.array(v)@adj)%abs(d)
            p=tuple(Q(int(k),abs(d)) for k in w)
            R.add((*p,(-sum(p))%1))
    return R,den
R,den=residues()
D=reduce(lcm,[x.denominator for p in R for x in p],1)
print("determinants, lattice denominator, residues:",den,D,len(R))
P=[]
for p in R:
    r=int(sum(p))
    for a in range((N-r)//4+1):
      for b in range(a,(N-r-a)//3+1):
        for c in range(b,(N-r-a-b)//2+1):
            v=tuple(i*D+int(f*D) for i,f in zip((a,b,c,N-r-a-b-c),p))
            if sorted(v)==list(v): P.append(v)
en=[(i,j) for i in range(H+1) for j in range(i,N+1-i)]
mn=list(it.combinations_with_replacement(range(H+1),2))
ns=len(en); nt=len(mn)
def key(i,j):return tuple(sorted((i,j)))
E={p:i for i,p in enumerate(en)}
M={p:i+ns for i,p in enumerate(mn)}
A=np.zeros((len(P),ns+nt),dtype=int)
for row,v in zip(A,P):
    s=[min(v[0]+v[j],D*N-v[0]-v[j]) for j in (1,2,3)]
    for nodes,pairs,sg in [(E,it.combinations(v,2),1),(M,it.combinations(s,2),-1)]:
        for x,y in pairs:
            (i,f),(j,g)=divmod(x,D),divmod(y,D)
            t=max(f+g-D,0) if sg==1 else min(f,g)
            for u,w in [((i,j),D-f-g+t),((i+1,j),f-t),
                        ((i,j+1),g-t),((i+1,j+1),t)]:
                if w: row[nodes[key(*u)]]+=sg*w
A=np.unique(A,axis=0)
eh=np.zeros(ns,int); mh=np.zeros(nt,int)
for i in range(N):
    for j in range(N-i):
        for T in [[(i,j),(i+1,j),(i,j+1)]]+([[(i+1,j+1),(i,j+1),(i+1,j)]] if i+j<N-1 else []):
            l=[N-x-y+(min(N-x-y,x+y) if max(i,j)<H else 0) for x,y in T]
            for p,w in zip(T,l):eh[E[key(*p)]]+=sum(l)+w
for i,j in it.product(range(H),repeat=2):
    for T in [[(i,j),(i+1,j),(i+1,j+1)],[(i,j),(i,j+1),(i+1,j+1)]]:
        for p in T:mh[M[key(*p)]-ns]+=4
print("independent test dimensions:",A.shape,flush=True)
# Minimize l1 size subject to a strictly positive separating gap at 17/24.
# First try keeping m only at a single node or a small square near the center.
A1=csr_matrix(np.c_[A[:,:ns],-A[:,:ns],A[:,ns:]])
gap=np.r_[eh,-eh,-17*mh] # 2*N*(17/24)=17
def tryfit(at):
    s=linprog(np.ones(2*ns+nt),A_ub=A1,b_ub=np.zeros(A.shape[0]),A_eq=[gap],b_eq=[1.],
              bounds=[(0,None)]*(2*ns)+[(0,None if p in at else 0) for p in mn],method="highs")
    if not s.success:return
    q=[Q(float(x)).limit_denominator(10**8) for x in np.r_[s.x[:ns]-s.x[ns:2*ns],s.x[2*ns:]]]
    L=reduce(lcm,[x.denominator for x in q],1)
    w=np.array([int(x*L) for x in q],dtype=object)
    w//=reduce(gcd,w)
    if max(A@w)>0:
        print("rationalization failed"); return
    lo=Q(int(eh@w[:ns]),2*N*int(mh@w[ns:]))
    print("allowed m:",len(at),"nonzero e,m:",sum(w[:ns]!=0),sum(w[ns:]!=0),
          "bound:",lo,"max coefficient:",max(abs(w)),flush=True)
    return (sum(w!=0),max(abs(w)),w.tolist(),lo)
out=[]
for k in (0,1,2,3,6):
    nodes=[p for p in mn if p[0]>=H-k]
    if k<=2:
        for p in nodes:
            z=tryfit([p])
            if z:out.append(z)
    z=tryfit(nodes)
    if z:out.append(z)
if out:
    _,_,w,lo=min(out)
    print("e in i-rows:",[[w[E[(i,j)]] for j in range(i,N+1-i)] for i in range(H+1)])
    print("m:",[(p,w[k]) for p,k in M.items() if w[k]])
    print("sum eh*e, sum mh*m:",eh@np.array(w[:ns],object),mh@np.array(w[ns:],object))
```

