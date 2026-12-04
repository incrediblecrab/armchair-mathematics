```python
from itertools import combinations
from collections import Counter
from math import factorial, comb, perm
import numpy as np
from scipy.optimize import linprog

# Generate pair kernels without summing over S_n. Mobius inversion on
# coordinate collisions gives a polynomial in n, sum X, sum Y and sum XY.
K=[(1,1,0),(1,1,1),(1,3,0),(1,3,1)]+[(3,3,k) for k in range(4)]
def partitions(a):
    if not a:
        yield []
        return
    for p in partitions(a[1:]):
        yield [[a[0]]]+p
        for j in range(len(p)):
            yield p[:j]+[[a[0]]+p[j]]+p[j+1:]
def poly(v):
    C=Counter()
    for part in partitions(v):
        ex=[0]*4
        m=1
        for block in part:
            t=0
            for b in block: t^=b
            ex[t]+=1
            m*=(-1)**(len(block)-1)*factorial(len(block)-1)
        C[tuple(ex)]+=m
    return C
P=[]
for a,b,k in K:
    p=poly([1]*(a-k)+[2]*(b-k)+[3]*k)
    if a!=b: p.update(poly([1]*(b-k)+[2]*(a-k)+[3]*k))
    P.append(p)

atoms=np.array([[(-1)**((j>>i)&1) for i in range(3)] for j in range(8)])
T=np.column_stack([atoms,atoms[:,0]*atoms[:,1],atoms[:,1]*atoms[:,2],atoms[:,2]*atoms[:,0]])
def kernels(n,M):
    M=M.astype(float)/n
    x,y,z,r,s,t=M.T
    result=[]
    for (a,b,k),p in zip(K,P):
        V=0.
        for X,Y,R in [(x,y,r),(y,z,s),(z,x,t)]:
            for (i,j,l,h),c in p.items():
                V=V+(c*(float(n)**(i+j+l+h)/perm(n,a+b-k)))*(X**j)*(Y**l)*(R**h)
        result.append(V)
    return np.array(result).T
def eliminate(V,c=0):
    # Diagonal identities eliminate the last four orbit sums.
    return np.stack([c+V[...,7],V[...,0]-V[...,6],V[...,1]-V[...,7],
                     V[...,2]-2*V[...,5],V[...,3]-2*V[...,6]],axis=-1)

E=np.eye(8)
def blocks(n):
    # Exact harmonic blocks for the PSD Gram on singleton and triple coefficients
    A=E[0]+E[1]; AB=E[2]+E[3]; B=sum(E[4:])
    a=E[1]-A/n
    b=E[3]-3*AB/n
    c=sum(k*E[4+k] for k in range(4))-9*B/n
    D=E[6]+3*E[7]-9*B/comb(n,2)-4*c/(n-2)
    F=E[7]-B/comb(n,3)-c/comb(n-2,2)-D/(n-4)
    return eliminate(np.array([[A,AB,B],[a,b,c]])),eliminate(np.array([D,F]))

def grid(d):
    B=np.array(list(combinations(range(d+3),3)),int)
    return np.diff(B,axis=1,prepend=-np.ones((len(B),1),dtype=int),append=np.full((len(B),1),d+3))-1
def counts(n):
    out=[]
    def add(cols,data):
        t=np.zeros((len(data),8),int)
        t[:,cols]=data
        out.append(t)
    add([4,5,6],[[1,1,n-2]])
    k=np.unique(np.linspace(0,n-1,min(201,n)).round().astype(int))
    add([2,4,7],np.column_stack([k,n-1-k,np.ones(len(k),int)]))
    g=grid(min(n,38)); h=g*n//min(n,38)
    h[:,3]=n-h[:,:3].sum(axis=1)
    add([0,4,6,7],h)
    # Also sample all tetrahedron types; preserve near-boundary laws.
    g=grid(min(n,9)); h=g*n//min(n,9); h[:,3]=n-h[:,:3].sum(axis=1)
    for cols in combinations(range(8),4):
        add(list(cols),h)
    return np.unique(np.concatenate(out),axis=0)

def run(n):
    C=counts(n)
    H=eliminate(kernels(n,C@T),1)
    B,F=blocks(n)
    H=np.concatenate([H,F,B[:,0],B[:,2]])
    scale=np.max(np.abs(H),axis=1)
    use=scale>1e-10
    labels=np.flatnonzero(use).tolist()
    H=H[use]/scale[use,None]
    for it in range(45):
        s=linprog([-1,-1,0,0],A_ub=-H[:,1:],b_ub=H[:,0],
                  bounds=(None,None),method="highs")
        if not s.success:
            print(n,s.message,flush=True)
            return
        y=np.r_[1,s.x]
        if it==0: first=-s.fun
        new=[]
        for j,(aa,ab,bb) in enumerate(B):
            e,V=np.linalg.eigh([[aa@y,ab@y],[ab@y,bb@y]])
            if e[0]<-1e-8:
                u,v=V[:,0]
                row=u*u*aa+2*u*v*ab+v*v*bb
                new.append(row/np.max(np.abs(row)))
                labels.append((j,round(u,7),round(v,7)))
        if not new: break
        H=np.vstack([H,new])
    print("n",n,"bound before/after 2x2 PSD cuts",first,-s.fun,
          "moments",np.round(s.x,7),flush=True)
    for i in np.flatnonzero(s.ineqlin.marginals < -1e-6):
        j=labels[i]
        print(" ",C[j].tolist() if isinstance(j,int) and j<len(C) else j,
              "normalized dual weight",round(-s.ineqlin.marginals[i],7),flush=True)
for n in [9,16,24,40,80,200,600]: run(n)
```
