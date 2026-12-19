```python
from itertools import combinations, product
from math import factorial
import numpy as np

def braid_test(n, m):
    k = n - m - 1
    # Encode u(lambda_m + lambda_{m+1}): one signed 1, k signed 2s.
    # The stabilizer is D_m x S_k; w is maximal in its right stabilizer coset.
    p = 5 ** np.arange(n, dtype=np.int64)
    offset = 2 * p.sum()
    signs = np.array(list(product((-1, 1), repeat=k+1)), dtype=np.int64)
    codes = np.sort(np.concatenate([
        offset + signs @ np.r_[p[b], 2*p[list(tail)]]
        for b in range(n)
        for tail in combinations([i for i in range(n) if i != b], k)
    ]))
    X = ((codes[:, None] // p) % 5 - 2).astype(np.int16)
    T = [(i,j,s) for i,j in combinations(range(n),2) for s in (1,-1)]
    S = [(0,1,-1)] + [(i,i+1,1) for i in range(n-1)]
    E = {}
    for i,j,s in T:
        delta = ((X[:,j]-X[:,i]).astype(np.int64)*(p[i]-p[j]) if s == 1
                 else -(X[:,i]+X[:,j]).astype(np.int64)*(p[i]+p[j]))
        y = codes + delta
        ids = np.searchsorted(codes, y)
        assert np.array_equal(codes[ids], y)
        E[i,j,s] = ids.astype(np.int32)

    w = list(range(-1,-n-1,-1))
    w[m-1], w[m+1] = w[m+1], w[m-1]
    rev = []
    while True:
        a = next(((i,j,s) for i,j,s in S
                  if (w[j]-w[i] if s == 1 else w[i]+w[j]) < 0), None)
        if a is None:
            break
        rev.append(a)
        i,j,s = a
        w[i], w[j] = s*w[j], s*w[i]
    assert w == list(range(1,n+1)) and len(rev) == len(T)-3
    I = np.zeros(len(codes), dtype=bool)
    I[np.searchsorted(codes, offset + p[m] + 2*p[m+1:].sum())] = True
    # Read a reduced word right-to-left, applying left simple reflections.
    for a in rev:
        I |= I[E[a]]

    A = ((X[:,:m] != 2) & (X[:,:m] != -2)).all(axis=1) & (X[:,m:] != 2).all(axis=1)
    Ap = (X[:,m+1:] < 0).all(axis=1)
    F = k + (np.sign(X[:,m:])*(abs(X[:,m:])==2)).sum(axis=1)
    G = k + np.sign(X[:,m+1:]).sum(axis=1)
    d, f, g, c = np.zeros((4,len(I)), dtype=np.int16)
    for y in E.values():
        d += I[y]
        f += A[y]
        g += Ap[y]
        c += (A & Ap)[y]
    q = d-len(rev)
    zero = I & (q==0)
    assert np.array_equal(~I,A|Ap) and np.all(q[I]==(3-f-g+c)[I])
    assert np.array_equal(zero,I & (F==1) & (G==1))
    assert np.array_equal(zero,I & (f==2) & (g==2)) and np.all(c[zero]==1)
    bad = violations = 0
    for (i,j,s),y in E.items():
        # Positive pairing with e_j - s*e_i means upward for every lift.
        # Zero pairing fixes the flag, hence cannot change the degree.
        up = X[:,j]-s*X[:,i] > 0
        bad += int((zero & up & I[y] & (q[y]>0)).sum())
        violations += int((up & ((F[y]>F)|(G[y]>G[:,]))).sum())
    # If F=G=1 the marked coordinate either has low/middle magnitude
    # (4*k*m*m choices of flag), or high magnitude (2*m*k*(k-1)).
    nz = int(zero.sum())
    assert nz == 2*m*k*(2*m+k-1)
    fiber = 2**(m-1)*factorial(m)*factorial(k)
    print(n,m,len(codes),int(I.sum()),nz,nz*fiber,bad,violations,flush=True)

print("n m all_flags interval_flags zero_flags zero_elements zero_to_positive_edges F_or_G_increases")
for n in (8,10):
    for m in range(2,n-1):
        braid_test(n,m)
```
