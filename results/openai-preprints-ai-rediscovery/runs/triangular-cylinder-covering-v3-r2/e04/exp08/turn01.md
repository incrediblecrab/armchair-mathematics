```python
from fractions import Fraction as Q
from math import factorial, sqrt
from itertools import permutations
import numpy as np
from scipy.optimize import linprog

# Unit edge; a,b are the two omitted barycentric coordinates.
# Saturated triangle coordinates are (2a,2b,1-2a-2b).
# Normalize the putative measure to a probability by dividing by h=1/(4sqrt(2)).
phi_mass = Q(factorial(3)**3, factorial(11))
print("saturated integral of phi / h =", phi_mass)
# For density 1_K+1_O the axial conditional second moment is
# ((1-s)^3+s^3)/12, s=a+b. Its transverse Hessian has eigenvalues 0,1.
print("two normalized second-variation excesses for 1_K+1_O:",
      phi_mass, 2*phi_mass)

def experiment(N,n,order):
    # Exchangeable discretized probability, odd denominator avoids the seam.
    pts = np.array([(a,b,c,N-a-b-c)
                    for a in range(N//4+1)
                    for b in range(a,(N-a)//3+1)
                    for c in range(b,(N-a-b)//2+1)],dtype=float)/N
    pairs=list(permutations(range(4),2))
    A=np.array([2*pts[:,i] for i,j in pairs])
    B=np.array([2*pts[:,j] for i,j in pairs])
    C=1-A-B
    mask=C>0
    C=np.maximum(0,C)
    X2=np.array([((pts[:,k]-pts[:,l])/2)**2 for i,j in pairs
                 for k,l in [sorted(set(range(4))-{i,j})]])
    def mon(p):
        i,j,k=p
        return A**i*B**j*C**k
    def norm(p): # reciprocal of the normalized saturated integral
        i,j,k=p
        return factorial(i+j+k+2)/(factorial(i)*factorial(j)*factorial(k))
    def avg(U):
        return np.mean(mask*U,axis=0)
    eq=[]
    for i in range(n+1):
        for j in range(i,n-i+1):
            p=(i,j,n-i-j)
            eq.append(avg(norm(p)*mon(p)))
    ub=[]
    for i in range(order+1):
        for j in range(i,order-i+1):
            p=(i+3,j+3,order-i-j+3)
            for d,sc in [((2,-2,0),1), ((1,1,-2),2)]:
                D=np.zeros_like(A)
                for k,l in permutations(range(3),2):
                    q=list(p); q[k]-=1; q[l]-=1
                    D+=d[k]*d[l]*p[k]*p[l]*mon(q)
                for k in range(3):
                    q=list(p); q[k]-=2
                    D+=d[k]**2*p[k]*(p[k]-1)*mon(q)
                ub.append(avg(sc*norm(p)*D*X2))
    # Minimize max E[x^2 D_v^2 phi] / integral(phi); sharp dual needs <= -1.
    ne=len(eq); nu=len(ub)
    lp=linprog(np.r_[np.zeros(len(pts)),1.0],
               A_ub=np.c_[ub,-np.ones(nu)],b_ub=np.zeros(nu),
               A_eq=np.c_[eq,np.zeros(ne)],b_eq=np.ones(ne),
               bounds=[(0,None)]*len(pts)+[(None,None)],method='highs')
    return (len(pts),ne,nu,lp.message,round(lp.fun,7) if lp.success else None)
for n,o in [(6,0),(8,2),(10,4)]:
    print(n,o,experiment(65,n,o))
```
