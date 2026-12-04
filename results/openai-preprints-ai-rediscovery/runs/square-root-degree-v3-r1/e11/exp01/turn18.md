```python
from math import comb
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Test the 7-slot quintic obstructions against simultaneous restrictions in
# EVERY coordinate. No permutation invariance of the truth table is used.
# If G has homogeneous numerator C of degree 5, the i-th difference has
# a degree-4 numerator E. The two restrictions have numerators C-zE, C+E.
# Over all coordinates, sum E[k] = (k+1)C[k+1]-(5-k)C[k].
d=5
def ch(n,k):
    return comb(n,k) if 0<=k<=n else 0
U=np.array([comb(5,i) for i in range(6)])
def jet(d,q,h):
    return np.array([[sum(comb(i,r)*comb(d-i,k-r)*(-1)**(k-r)*
                          h**(i-r)*(q-h)**(d-i-k+r)
                          for r in range(max(0,k+i-d),min(i,k)+1))
                      for i in range(d+1)] for k in range(d+1)],dtype=np.int64)
W=jet(5,2,1)
T=np.array([[sum(3**(5-i-j+2*r)*comb(i,r)*comb(5-i,j-r)
                 for r in range(max(0,j+i-5),min(i,j)+1))
             for i in range(6)] for j in range(6)],dtype=np.int64)
def capmat(n):
    return np.array([[ch(j,i)*ch(n-j,5-i)*(10//int(U[i]))
                      for i in range(6)] for j in range(n+1)],dtype=np.int64)
caps={n:capmat(n) for n in range(5,81)}
choose=np.array([[ch(n,k) for k in range(6)] for n in range(81)])
def sqmin(s,c):
    a=np.abs(s)//c
    return (2*a+1)*np.abs(s)-a*(a+1)*c

bias=[(2,1),(3,1),(3,2),(4,1),(4,3),(5,1),(5,4)]
Js=[jet(5,q,h) for q,h in bias]
Ds=[jet(4,q,h) for q,h in bias]
Crows=[np.vstack((U*0,U))]
nrows=[np.array([5,5])]
for t in range(1,32):
    L=t*(32-t); lim=10*(t+L)//32
    p,q,r=np.meshgrid(np.arange(26),np.arange(26),np.arange(-lim,lim+1),indexing='ij')
    p,q,r=p.ravel(),q.ravel(),r.ravel()
    for e in [0,1]:
        for h in [0,1]:
            a=5*e+(1-2*e)*p; b=5*h+(1-2*h)*q
            C=np.column_stack([np.full_like(p,e),a,r,t-e-h-a-b-r,b,np.full_like(p,h)])
            V=np.abs(C@W[1:].T)
            keep=V.sum(axis=1)<=L
            C,V=C[keep],V[keep]
            n=np.maximum(5,2*(5*L-V@np.arange(4,-1,-1))//32)
            while True:
                energy=sqmin(V,choose[n,1:])
                nn=np.minimum(n,np.maximum(5,2*(5*L-energy@np.arange(4,-1,-1))//32))
                if np.array_equal(n,nn): break
                n=nn
            keep=energy.sum(axis=1)<=L
            C,n=C[keep],n[keep]
            for (q0,h0),mat in zip(bias[1:],Js[1:]):
                J=C@mat.T
                v=J[:,0]; power=h0*(q0-h0)
                keep=(np.minimum(v,q0**5-v)>=min(h0,q0-h0)**5)&(
                    sqmin(J[:,1:],choose[n,1:])@np.array([power**k for k in range(1,6)])
                    <=v*(q0**5-v))
                C,n=C[keep],n[keep]
            for cap in np.unique(n):
                A=C[n==cap]; H=A@caps[cap].T
                A=A[((H>=0)&(H<=10*comb(int(cap),5))).all(axis=1)]
                if len(A): Crows.append(A); nrows.append(np.full(len(A),cap))

C=np.vstack(Crows); ar=np.concatenate(nrows)
def key(A):
    return (A+512)@np.array([1024**k for k in range(6)],dtype=np.int64)
keys=np.sort(key(C))
G={(e,v):C[(C[:,0]==e)&(C[:,1]==v)] for e in (0,1) for v in range(-25,31)}
def elevate(H):
    return np.pad(H,((0,0),(1,0)))+np.pad(H,((0,0),(0,1)))
H=elevate(elevate(C@T.T))
bad=np.flatnonzero(H.min(axis=1)<0)
print("necessary child states",len(C),"candidate parents at m=7",len(bad))

def star(c,n):
    n=int(n); D=np.arange(1,6)*c[1:]-np.arange(5,0,-1)*c[:-1]
    chunks=[G[int(c[0]),v] for v in [int(c[0]+c[1]),int(c[0]+c[1]-1)]
            if (int(c[0]),v) in G]
    A=np.vstack(chunks)
    E=c[1:]-A[:,1:]
    B=np.tile(c,(len(E),1)); B[:,:5]+=E
    k=key(B)
    keep=keys[np.minimum(np.searchsorted(keys,k),len(keys)-1)]==k
    A,B,E=A[keep],B[keep],E[keep]
    if n-1>=5:
        for X in (A,B):
            Xcap=X@caps[n-1].T
            ok=((Xcap>=0)&(Xcap<=10*comb(n-1,5))).all(axis=1)
            if X is A: valid=ok
            else: valid &= ok
        E=E[valid]
    if len(E)==0: return True,0
    cols=[n*E-D]
    budgets=[]
    for (q,h),Jg,Je in zip(bias,Js,Ds):
        t=int(Jg[0]@c); L=60*t*(q**5-t)
        # Each biased Fourier energy at level k is counted k times by
        # summing the (k-1)-energies of the coordinate differences.
        # All jets are integral in the q-scaled convention. Clear k by 60.
        cost=sqmin(E@Je.T,choose[n-1,:5])@np.array(
            [(60//k)*(h*(q-h))**k for k in range(1,6)],dtype=np.int64)
        cols.append((n*cost-L)[:,None])
        budgets.append(max(1,L))
    M=np.column_stack(cols)
    scale=np.array([1]*5+budgets)
    R=M/scale
    # In any realization n edges can be averaged to make the first 5
    # columns zero and all other columns nonpositive. Seek a separator.
    res=linprog([0]*M.shape[1]+[-1],A_ub=np.column_stack((-R,np.ones(len(R)))),
                b_ub=np.zeros(len(R)),bounds=[(-1,1)]*5+[(0,1)]*len(bias)+[(None,None)],
                method='highs')
    if not res.success: raise RuntimeError(res.message)
    if res.x[-1]>1e-8:
        # Count only exact integer certificates. No floating infeasibility
        # decision is used as evidence.
        y=np.rint(res.x[:-1]*10**14/scale).astype(np.int64)
        if np.all(y[5:]>=0) and np.min(M.astype(object)@y.astype(object))>0:
            return True,len(E)
    return False,len(E)

surv=[]; cuts=0
for i in bad:
    if tuple(C[i])>tuple(C[i,::-1]): continue
    cut,edges=star(C[i],ar[i])
    if cut: cuts+=1
    else: surv.append((i,edges))
print("up to reversal: exact star exclusions",cuts,"survivors",len(surv))
if surv:
    i,j=min(((i,j) for i,_ in surv for j in range(8) if H[i,j]<0),
            key=lambda ij:Fraction(int(H[ij]),comb(7,ij[1])))
    print("worst surviving ordinate",Fraction(int(H[i,j]),1024*comb(7,j)),
          "j",j,"profile",C[i].tolist(),"arity cap",ar[i])
```
