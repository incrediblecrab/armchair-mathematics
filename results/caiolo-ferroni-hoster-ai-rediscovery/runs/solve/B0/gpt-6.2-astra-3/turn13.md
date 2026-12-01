```python
from math import comb
from fractions import Fraction
import numpy as np

def linmul(a,b):
    v=[0]*(len(a)+1)
    for i,c in enumerate(a):
        v[i]+=b*c
        v[i+1]+=c
    return v

def paving(r):
    # For rank r paving, the penultimate-flat chain formula uses
    # c_j=sum_{rk F=j}|mu(F,E)|, j=0,...,r-2. Per hyperplane of
    # size h, c_j/c_0 has building blocks C(r-2,j)*hn/((h-j)(n-j)).
    d=r-1; m=d//2
    A=[[1],[1]]
    for i in range(2,r):
        b=A[-1]
        A.append([(k+1)*(b[k] if k<len(b) else 0)+(i-k)*(b[k-1] if k else 0) for k in range(i)])
    G=[]
    for j in range(r-1):
        H=[int(j==0)] + [0]*d
        for k,t in enumerate(A[j]):
            for l in range(1,r-j):
                H[k+l]+=t
        assert H==H[::-1]
        g=[]
        for k in range(m+1):
            g.append(H[k]-sum(g[i]*comb(d-2*i,k-i) for i in range(k)))
        G.append(g)
    def columns(b):
        Z=[]
        for j in range(r-1):
            v=[1]
            for i in range(r-1):
                if i!=j:v=linmul(v,b-i)
            Z.append(v)
        return Z
    U=columns(r-1);V=columns(r)
    P=[[sum(comb(r-2,j)*U[j][i]*V[j][l]*G[j][k] for j in range(r-1)) for k in range(m+1)] for i in range(r-1) for l in range(r-1)]
    # Select common sign witnesses at -z, for all positive-coefficient monomials in h-(r-1), n-r.
    # Work in gamma; for some monomials the leading coefficient vanishes, but global degree is full.
    w=[]
    for k in range(1,m):
        found=None
        for den in range(1,151):
            for num in range(1,1+den*3):
                if w and num*w[-1].denominator<=w[-1].numerator*den:continue
                if all((-1)**k*sum(a*(-num)**t*den**(m-t) for t,a in enumerate(p))>0 for p in P):
                    found=Fraction(num,den);break
            if found:break
        if not found:break
        w.append(found)
    print(r,"exact witnesses",str(w),"full",len(w)==m-1,"leading nonnegative",min(p[-1] for p in P)>=0,"leading strictly at origin",P[0][-1]>0,flush=True)
for r in range(5,13):
    paving(r)
```
