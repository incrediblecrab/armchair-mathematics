```python
import mpmath as mp
import numpy as np
from scipy.linalg import svdvals

def section(n):
    C = mp.eye(1)
    for j in range(n.bit_length()-1, 0, -1):
        d = C.rows
        B = mp.zeros(2*d)
        c = mp.mpf(4)**(-(1 << j))
        for a in range(d):
            B[2*a,2*a] = B[2*a+1,2*a] = 1
            B[2*a+1,2*a+1] = -1
            for b in range(d):
                B[2*a,2*b+1] = c*C[a,b] - int(a == b)
        C = B
    return C

def root(m, pattern):
    k = m.bit_length()-1
    w = [4**sum((k-l)*(1<<l) for l in range(k) if j & (1<<l))
         for j in range(m)]
    phase = [mp.expjpi(mp.mpf(j)/m) for j in range(2*m)]
    signs = [1 if pattern[s % len(pattern)] == '+' else -1 for s in range(m)]
    alpha = [sum(signs[s]*phase[(s*(1-2*j)) % (2*m)] for s in range(m))/m
             for j in range(m)]
    # Populate entries explicitly: mp.matrix(n,n,lambda ...) gave zero matrices.
    Y = mp.matrix([[w[i]*alpha[(i-j) % m]/(2*m*w[j]) for j in range(m)]
                   for i in range(m)])
    for l in range(k):
        b = 1 << l
        for i in range(m):
            if not (i & b):
                for j in range(m):
                    Y[i,j] += Y[i+b,j]
        for j in range(m):
            if j & b:
                for i in range(m):
                    Y[i,j] -= Y[i,j-b]
    assert mp.mnorm(Y*Y-section(m)/4, 'inf') < mp.mpf('1e-30')
    return Y

def array(M):
    return np.array(M.tolist(), dtype=complex)

def measure(Y, n):
    X = Y[:n,:n]
    A = section(n)/4
    I = mp.eye(n)
    R = I + X.H*X
    L = I + X*X.H
    Z = R**-1
    B = X*Z
    P = np.block([[array(B*X.H), array(B)], [array(B.H), array(Z)]])
    assert max(np.linalg.norm(P@P-P), np.linalg.norm(P-P.conj().T)) < 1e-11
    S = np.block([[np.zeros((n,n)), array(A)], [np.eye(n), np.zeros((n,n))]])
    leak = svdvals((np.eye(2*n)-P)@S@P)[0]
    # Cholesky isometric frames give the same singular values as positive square roots.
    D = A-X*X
    normdef = svdvals(array((mp.cholesky(L)**-1)*D*(mp.cholesky(R).H**-1)))[0]
    assert abs(leak-normdef) < 1e-11
    W = mp.diag(list(range(1,n+1)))
    e = I[:,0]
    pin = mp.lu_solve(W+X.H*W*X,e)[0].real
    comp = mp.lu_solve(L,e)[0].real
    return tuple(round(float(y),10) for y in (normdef,pin,comp))

for n in (4,8,16):
    mp.mp.dps = 9*n+70
    for p in ("+", "+-", "+++-", "+---", "++--", "+++--+--"):
        exact = measure(root(n,p),n)
        compressed = measure(root(2*n,p),n)
        if n == 4 and p == "+---":
            assert abs(compressed[0]-0.4516789144) < 1e-7
        print(n,p,"exact",exact,"compressed",compressed,flush=True)
```
