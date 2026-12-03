```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[v] = "1"
import numpy as np
import mpmath as mp
from scipy.linalg import svdvals

def chart(n, compressed, parity):
    m = 2*n if compressed else n
    k = m.bit_length()-1
    mp.mp.prec = 6*n + 160
    # All-plus Fourier coefficients, without cancellation from summing phases.
    a = [2/(m*(1-mp.expjpi(mp.mpf(1-2*j)/m))) for j in range(m)]
    w = [2*sum((k-l)*(1<<l) for l in range(k) if j & (1<<l)) for j in range(n)]
    d = [v-(k+1)+(2*n if compressed else 0) for v in w] + w
    hi = sorted(range(2*n),key=lambda j:-d[j])[:n]
    top = [j for j in hi if j<n]
    known = [j-n for j in hi if j>=n]
    free = [j for j in range(n) if j not in known]
    other = [j for j in range(n) if j not in top]
    eps = (-1)**parity * mp.power(4,-n)
    def K(i,j):
        return a[(i+n-j)%m]+eps*a[(i-j)%m] if compressed else a[(i-j)%m]
    def sub(I,J):
        return mp.matrix([[K(i,j) for j in J] for i in I])
    B = sub(top,free)
    U = B**-1
    assert mp.mnorm(B*U-mp.eye(len(top)), 'inf') < mp.mpf('1e-22')
    V = -U*sub(top,known)
    C = sub(other,free)*U
    D = sub(other,known)+sub(other,free)*V
    hi = top + [n+j for j in known]
    F = mp.zeros(2*n,n)
    for t,i in enumerate(hi):
        F[i,t] = 1
    for inds,b1,b2 in (([n+j for j in free],U,V),(other,C,D)):
        for t,i in enumerate(inds):
            for j,h in enumerate(hi):
                b = b1[t,j] if j<len(top) else b2[t,j-len(top)]
                F[i,j] = mp.ldexp(1,d[i]-d[h])*b
    # Max-volume row exchanges before converting the graph frame to binary64.
    swaps = 0
    while True:
        r,s = max(((i,j) for i in range(2*n) if i not in hi for j in range(n)),
                  key=lambda ij: abs(F[ij]))
        if abs(F[r,s]) <= 2:
            break
        row,col = F[r,:], F[:,s]/F[r,s]
        row[0,s] -= 1
        F -= col*row
        hi[s] = r
        swaps += 1
        assert swaps <= 4*n
    return np.array(F.tolist(),complex), swaps

def run(n,compressed):
    m = 2*n if compressed else n
    i = np.arange(n)
    Z = ((i[:,None]&i)==i[:,None]).astype(float)
    A = np.eye(1)
    for j in range(n.bit_length()-1,0,-1):
        A = (np.kron(np.eye(len(A)),[[1.,-1.],[1.,-1.]]) +
             4.**(-(1<<j))*np.kron(A,[[0.,1.],[0.,0.]]))
    sw = np.sqrt(np.tile(1+i,2))
    r = 1<<((n.bit_length()-1)//2)
    rows = []
    for parity in range(2 if compressed else 1):
        F,swaps = chart(n,compressed,parity)
        for t in range(parity,m,2 if compressed else 1):
            # f'_s=exp(-pi*i*t/m) f_{s+t}; compression folds index i+n into i.
            phase = np.exp(2j*np.pi*t*i/m)[:,None]
            q = np.exp(-1j*np.pi*t/m) * ((-1)**t if compressed else 1)
            E = np.vstack((q*(Z@(phase*F[:n])),Z@(phase*F[n:])))
            G = np.linalg.qr(E)[0]
            SG = np.vstack((A@G[n:]/4,G[:n]))
            leak = svdvals(SG-G@(G.conj().T@SG))[0]
            Gw = np.linalg.qr(sw[:,None]*E)[0]
            pin = np.vdot(Gw[n],Gw[n]).real
            comp = 1-np.vdot(G[0],G[0]).real
            # Every unit graph vector carries at least delta norm-squared past r-1.
            delta = 1-svdvals(np.vstack((G[:r],G[n:n+r])))[0]**2
            rows.append((leak,pin,comp,delta,t))
    if not compressed:
        assert max(x[0] for x in rows)<1e-9
    base = next(x for x in rows if x[-1]==0)
    if n==16 and compressed:
        assert abs(base[0]-0.5422833339)<1e-8
    fmt = lambda x: tuple(round(float(y),9) for y in x)
    print("N",n,"compressed" if compressed else "exact","r",r,
          "base (leak,pin,comp,tail,t)",fmt(base),
          "minLeak",fmt(min(rows)),"maxPin",fmt(max(rows,key=lambda x:x[1])),
          "minTail",round(min(x[3] for x in rows),9),flush=True)

for n in (8,16,32,64):
    for compressed in (False,True):
        run(n,compressed)
```
