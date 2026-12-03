```python
import math
import numpy as np
import mpmath as mp
from scipy.linalg import solve_toeplitz, matmul_toeplitz

# d_j=2^(-j/64); normalized dilates F_{d_j}/sqrt(d_j).
S, D, H = 2**46, 2**19, 64
def root_scaled(j, h):
    # floor(S * 2^(j/h)), with an exact integer check
    v = 1 << (46*h+j)
    k = int(S*2**(j/h))
    while k**h > v:
        k -= 1
    while (k+1)**h <= v:
        k += 1
    return k

def ceildiv(x,y):
    return -(-x//y)

def gram(j):
    qsqrt = 2**(j/(2*H))
    base = math.log(2)/2
    if j == 0:
        return 2*base
    if 3*j >= 2*H*19:
        return base/qsqrt
    R, V = root_scaled(j,H), root_scaled(j,2*H)
    # Omit t >= N from the centered integral, costing <= 1/(2*N*q^(3/2)).
    N = 2*ceildiv(D*S*S,4*R*V)
    X = S//np.arange(N,0,-1,dtype=np.int64)
    prefix = np.zeros(N,dtype=np.int64)
    prefix[1:] = np.cumsum(np.diff(X)*(np.arange(N-1)%2 == 0))
    m0, m1 = R//S, ceildiv((R+1)*N,S)
    m = np.arange(m0,m1+1,dtype=np.int64)
    Y = np.clip(R//m,X[0],S)
    i = np.searchsorted(X,Y,side="right")-1
    A = prefix[i]+(Y-X[i])*(i%2 == 0)
    both = (A[:-1]-A[1:])[(1-m0%2)::2].sum()
    return (base+(2*int(both)-int(prefix[-1]))/(2*S))/qsqrt

h = math.log(2)/H
T = 14
phase = np.exp((-0.5+1j*T)*h)
moment = complex(mp.altzeta(1+1j*T)/(1+1j*T))
nmax = 2049
G = np.array([gram(j) for j in range(nmax)])
for n in [1025,1281,1537,1793,2049]:
    b = moment.conjugate()*phase**np.arange(n)
    c = solve_toeplitz(G[:n],b)
    # The candidate is now Gaussian rational, independent of the solver's accuracy.
    c = (np.rint(c.real*2**24)+1j*np.rint(c.imag*2**24))/2**24
    Q = np.vdot(c,matmul_toeplitz(G[:n],c)).real
    E = 1-2*np.vdot(c,b).real+Q
    B = np.abs(c).sum()
    print("n",n,"squared error estimate",E,"coeff l1",B,
          "Gram allowance at 2^-18 per entry",B*B*2**-18,
          "quadratic form",Q)
```
