```python
import numpy as np
import mpmath as mp
from scipy.linalg import svdvals

def weights(m):
    k = m.bit_length()-1
    return [4**sum((k-l)*(1<<l) for l in range(k) if (j>>l)&1)
            for j in range(m)]

def boolean_similarity(Y):
    # Z Y Z^{-1}, Z_{ij}=1 iff i is a submask of j.
    n = Y.rows
    for l in range(n.bit_length()-1):
        bit = 1<<l
        for i in range(n):
            if not (i&bit):
                for j in range(n):
                    Y[i,j] += Y[i+bit,j]
        for j in range(n):
            if j&bit:
                for i in range(n):
                    Y[i,j] -= Y[i,j-bit]
    return Y

def section(n):
    C = np.eye(1)
    D = np.array([[1.,-1.],[1.,-1.]])
    R = np.array([[0.,1.],[0.,0.]])
    for j in range(n.bit_length()-1,0,-1):
        C = np.kron(np.eye(len(C)),D) + 4.**(-(1<<j))*np.kron(C,R)
    return C

def root_graph(n,m,signs):
    w = weights(m)
    eta = mp.expj(mp.pi/m)
    phase = [eta**j for j in range(2*m)]
    alpha = [sum(signs[s]*phase[(s*(1-2*j))%(2*m)] for s in range(m))/m
             for j in range(m)]
    # In the Boolean basis z_j, (m^2 A_m) z_j = (w_{j+1}/w_j) z_{j+1}
    # cyclically. Compression sums the two Boolean row blocks if m=2n.
    X = boolean_similarity(mp.matrix(n,n,lambda i,j:
        sum(w[i+h]*alpha[(i+h-j)%m] for h in range(0,m,n))/(2*m*w[j])))
    I = mp.eye(n)
    R = (I+X.H*X)**-1
    B = X*R
    L = B*X.H
    P = np.block([[np.array(L.tolist(),complex),np.array(B.tolist(),complex)],
                  [np.array(B.H.tolist(),complex),np.array(R.tolist(),complex)]])
    eps = max(np.linalg.norm(P@P-P),np.linalg.norm(P-P.conj().T))
    assert eps < 1e-10, (n,m,eps)
    S = np.block([[np.zeros((n,n)),section(n)/4],
                  [np.eye(n),np.zeros((n,n))]])
    leak = svdvals((np.eye(2*n)-P)@S@P)[0]
    W = mp.diag(list(range(1,n+1)))
    e = mp.zeros(n,1)
    e[0] = 1
    pin = mp.lu_solve(W+X.H*W*X,e)[0]
    comp = 1-L[0,0]
    return tuple(round(float(y),9) for y in (leak,pin.real,comp.real))

for n in (4,8,16):
    mp.mp.dps = 7*n+55
    for p in ("+", "+-", "+++-", "+---", "++--", "+++--+--"):
        for m in (n,2*n):
            signs = [1 if p[s%len(p)]=="+" else -1 for s in range(m)]
            print(n, "exact" if m==n else "compressed", p,
                  root_graph(n,m,signs),flush=True)
```
