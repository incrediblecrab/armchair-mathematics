```python
from math import comb, lcm, sqrt, floor
from itertools import product
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# At a fixed point, bound each signed derivative by a linear-programming
# certificate on an entire dyadic interval, not just at its midpoint.
# Variables y_j are the fractions of layer j with negative output.
# Integral layer counts are used for branching if the LP relaxation is loose.
def test(n, d, deadline, limit=1400):
    cap = [comb(n,j) for j in range(n+1)]
    J = lcm(n,*cap)
    z = np.arange(n+1,dtype=object)
    I = np.eye(n+1,dtype=object)
    D = np.zeros_like(I)
    for i in range(n+1):
        if i<n: D[i] += (n-i)*(I[i+1]-I[i])
        if i: D[i] += i*(I[i]-I[i-1])
    # D@y are degree-n Bernstein coefficients of h'. E@y=0 expresses deg<=d.
    E = np.array([[(-1)**(k-j)*comb(k,j) if j<=k else 0 for j in range(n+1)]
                  for k in range(d+1,n+1)],dtype=object).reshape(-1,n+1)
    left = np.array([[2**(n-i)*comb(i,j) if j<=i else 0 for j in range(n+1)]
                     for i in range(n+1)],dtype=object)
    right = left[::-1,::-1]
    weight = np.array(cap,dtype=float)/2**n
    nodes=0
    def cover(R, den, depth, lo, hi, sig, K):
        nonlocal nodes
        nodes+=1
        if nodes>limit or monotonic()>deadline: return False
        # F=(h-p)/(p^a (1-p)^b), where endpoint zeros forced by the
        # endpoint choices have been removed. Its Bernstein vector is
        # K@(y-z/n)/J. R/den restricts any Bernstein vector to this interval.
        RK=R@K; RD=R@D
        fm=weight@np.asarray(RK,dtype=float)/(den*J)
        dm=weight@np.asarray(RD,dtype=float)/den
        A=np.vstack([np.asarray(E,dtype=float),fm])
        b=np.r_[np.zeros(len(E)),fm@np.arange(n+1)/n]
        norms=np.maximum(1,np.abs(A).max(axis=1))
        m=len(b)
        opt=linprog(np.r_[-sig*dm,np.full(2*m,4096.)],
                    A_eq=np.column_stack([A/norms[:,None],np.eye(m),-np.eye(m)]),
                    b_eq=b/norms,bounds=list(zip(lo/np.array(cap),hi/np.array(cap)))+
                    [(0,None)]*(2*m),method='highs')
        scale=10**8
        if not opt.success: return False
        dual=np.array([round(float(v)*scale) for v in -opt.eqlin.marginals/norms],
                      dtype=object)
        lam=dual[-1]
        # All subsequent bound arithmetic uses arbitrary-precision integers.
        # At a root, sig*h' = sig*h' - (lam/scale)*F - (dual[:-1]/scale)*E@y.
        residual=sig*scale*J*RD-lam*RK-den*J*(dual[:-1]@E)
        low=np.array([int(l)*(J//c) for l,c in zip(lo,cap)],dtype=object)
        high=np.array([int(h)*(J//c) for h,c in zip(hi,cap)],dtype=object)
        upper=(np.maximum(residual,0)@high+np.minimum(residual,0)@low
               +lam*(RK@z)*(J//n))
        U=int(max(upper)); V=scale*den*J*J
        if U<=0 or U*U<=d*V*V: return True
        if depth>=3 and -opt.fun>sqrt(d)+1e-7:
            counts=opt.x[:n+1]*cap
            frac=[i for i in range(n+1) if lo[i]<hi[i] and
                  abs(counts[i]-round(counts[i]))>1e-6 and lo[i]<=counts[i]<=hi[i]]
            if frac:
                i=min(frac,key=lambda j:(hi[j]-lo[j],abs(counts[j]%1-.5)))
                k=floor(counts[i]); h=hi.copy(); h[i]=k
                l=lo.copy(); l[i]=k+1
                return cover(R,den,depth,lo,h,sig,K) and cover(R,den,depth,l,hi,sig,K)
        if depth>=13: return False
        return (cover(left@R,den*2**n,depth+1,lo,hi,sig,K) and
                cover(right@R,den*2**n,depth+1,lo,hi,sig,K))
    for u,v in [(0,1),(1,0),(0,0)]: # (1,1) conjugate to (0,0) via 1-h(1-p)
        a,b=int(u==0),int(v==1)
        K=np.zeros_like(I)
        for i,j in product(range(n+1),repeat=2):
            k=i-j+a
            if a<=j<=n-b and 0<=k<=a+b:
                K[i,j]=(J//cap[i])*cap[j]*comb(a+b,k)
        lo=np.zeros(n+1,dtype=int); hi=np.array(cap)
        lo[0]=hi[0]=u; lo[n]=hi[n]=v
        for sig in [-1,1]:
            if not cover(I,1,0,lo,hi,sig,K): return False,nodes
    return True,nodes

start=monotonic()
for n in range(9,16):
    line=[]
    for d in range(5,n): # d=n cannot win by the score bound
        if monotonic()-start>235: break
        ok,nodes=test(n,d,min(start+238,monotonic()+9))
        line.append((d,'excluded' if ok else 'open',nodes))
    print("arity",n,"(degree, result, nodes):",line,flush=True)
    if monotonic()-start>235: break
```
