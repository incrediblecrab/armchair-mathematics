```python
import numpy as np
from scipy import sparse
from scipy.special import zeta
from scipy.sparse.linalg import lsmr

alpha = 2*np.log(2)/(3*np.log(3))
b = 1+alpha
c = lambda j: (1+j)**(-b)
def ratio(j,k):
    n = 3**k-3**j
    return 0. if n>1074 else 2.**(-n)

# f_j = D_j 1.  E[f_j | digits >= k] = (-1/3)^(k-j) (a_k/a_j) f_k.
cap = 8
v = [2/3]*(cap+1)
for j in reversed(range(cap)):
    v[j] += ratio(j,j+1)**2*v[j+1]/3
def cov(j,k):
    if j>k: return cov(k,j)
    if j==k: return v[j] if j<=cap else 2/3
    return (-1/3)**(k-j)*ratio(j,k)*(v[k] if k<=cap else 2/3)

for m in range(9):
    d = 3**m
    rows,cols,data = [],[],[]
    wr,wc,wd = [],[],[]
    for j in range(m):
        h = 3**j
        for i in range(h,d):
            t,k = i//h,j
            while t%3==0: t//=3; k+=1
            rows.append(i); cols.append(i-h)
            data.append(c(j)*(-1)**j*(1 if t%3==1 else -1)*ratio(j,k))
        for i in range(h):
            wr.append(i); wc.append(i-h+d)
            wd.append(c(j)*(-1)**(m-j)*ratio(j,m))
    def mat(data,rows,cols):
        return sparse.csr_matrix((data,(rows,cols)),shape=(d,d))
    L,C = mat(data,rows,cols),mat(wd,wr,wc)
    # S = sum_{j>m} c_j f_j. Schur complement of f_m in Gram(f_m,S).
    u = sum(c(k)*cov(m,k) for k in range(m+1,cap+1))
    s = (2/3)*zeta(2*b,m+2)
    for k in range(m+1,cap+1):
        s += c(k)**2*(v[k]-2/3)
        s += 2*sum(c(j)*c(k)*cov(j,k) for j in range(m+1,k))
    q = s-u*u/v[m]
    I = sparse.eye(d,format='csr')
    F = sparse.vstack([L,np.sqrt(v[m])*(C+(c(m)+u/v[m])*I),np.sqrt(q)*I],format='csr')
    rhs = np.r_[np.ones(d),np.zeros(2*d)]
    sol = lsmr(F,rhs,atol=1e-12,btol=1e-12,maxiter=3000)
    x = sol[0]
    print(f"m={m}  eps={np.linalg.norm(F@x-rhs)/np.sqrt(d):.9f}  "
          f"||x||={np.linalg.norm(x)/np.sqrt(d):.7f}  "
          f"head_err={np.linalg.norm(L@x-1)/np.sqrt(d):.7f}  q={q:.7g}  it={sol[2]}")
```
