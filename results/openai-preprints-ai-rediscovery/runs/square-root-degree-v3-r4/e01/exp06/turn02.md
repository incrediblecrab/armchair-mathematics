```python
from math import comb
from itertools import product
import numpy as np
from scipy.optimize import linprog

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
def K(n,a,i):
    return sum((-1)**j*C(a,j)*C(n-a,i-j) for j in range(i+1))
def rows(m):
    for u,v in product([-1,1],repeat=2):
        for r,s in product(range(m+1),repeat=2):
            A,B=u*r,-v*s
            d=(0,3*(u-v)-A-B,4*(u+v)-A+B,A+B-u+v,A-B-2*(u+v))
            if d[1]<9 or d[2]>0 or (d[2]==0 and d[4]>0):
                continue
            if all((t:=4*C(m,a)+sum(d[i]*K(m,i,a) for i in range(1,5)))%8==0
                   and 0<=t<=8*C(m,a) for a in range(m+1)):
                yield u,v,r,s,d

# Partition coordinates into the r sensitive and m-r insensitive at the all-plus
# vertex. At the opposite vertex, t of the s sensitive coordinates lie in group 1.
# Unknown x_ij is the sum of 8*hat f(S) in bidegree (i,j).
def screen(m,u,v,r,s,d):
    b=m-r
    I=[(i,j) for i in range(min(r,4)+1) for j in range(min(b,4-i)+1)]
    N=len(I)
    def row(a,c):
        return [K(r,a,i)*K(b,c,j)/(C(r,i)*C(b,j)) for i,j in I]
    H=np.array([row(a,c) for a in range(r+1) for c in range(b+1)])
    D=np.array([[int(i+j==k) for i,j in I] for k in range(5)])
    E=np.vstack([D,row(1,0),row(0,1),row(r-1,b),row(r,b-1)])
    # Every coefficient is in (1/8)Z and Parseval gives sum (8*hat f)^2=64.
    # Per orbit of size h, sum of squares costs at least
    # (2*k+1)*abs(x)-k*(k+1)*h, for each integer k>=0.
    A=[]; B=[]
    for p,(i,j) in enumerate(I):
        h=C(r,i)*C(b,j)
        for k in range(1+int(8/h**0.5)):
            for sign in (-1,1):
                line=np.zeros(2*N)
                line[p]=sign*(2*k+1)
                line[N+p]=-1
                A.append(line); B.append(k*(k+1)*h)
    A=np.vstack([A,np.r_[np.zeros(N),np.ones(N)],
                 np.c_[H,np.zeros_like(H)],np.c_[-H,np.zeros_like(H)]])
    B=np.r_[B,64,np.full(2*len(H),8)]
    E=np.c_[E,np.zeros_like(E)]
    ret=[]
    for t in range(max(0,s-b),min(s,r)+1):
        rhs=np.r_[2*np.array(d),-8*u,8*u,8*v*(1-2*t/r),8*v*(1-2*(s-t)/b)]
        sol=linprog(np.zeros(2*N),A,B,E,rhs,bounds=[(-64,64)]*N+[(0,64)]*N,
                    method='highs')
        assert sol.status in (0,2),sol.message
        if sol.success:
            ret.append(t)
    return ret
for m in range(18,26):
    for u,v,r,s,d in rows(m):
        print(m,d,'sens',r,s,'possible overlaps',screen(m,u,v,r,s,d))
```
