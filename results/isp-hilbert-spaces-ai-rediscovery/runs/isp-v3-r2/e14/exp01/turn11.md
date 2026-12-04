```python
import numpy as np
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
from scipy.special import zeta

# Test whether the tail-energy floor on head-only inputs persists when
# deeper cylinder digits are allowed. Normalize S=sum_{r<=j<N} s_j J_j
# by sigma=||s||_2. Its vacuum moments tend to a classical complex Gaussian
# Z with Var(Re Z)=1/6, Var(Im Z)=1/2: only distinct-site pairings survive.
# The density of |Z|^2 is <= sqrt(3)*exp(-t). Thus with
# R_k(t)=L_k^(1)(t)/(k+1), R_k(0)=1 and E|R_k(|Z|^2)|^2<=sqrt(3)/(k+1).
# The cylinder input (S/sigma)^* q_k(SS*/sigma^2)1 / sigma, q=(1-R)/t,
# leaves exactly the polynomial residual on the block. Include all sites
# beyond N in its full tail residual; this does NOT yet invert the head.
b = 1 + 2*np.log(2)/(3*np.log(3))
J = np.array([[0,0,0],[1,0,0],[0,-1,0]], dtype=int)
K = 3

@lru_cache(None)
def raw(w):
    x = np.ones(3, dtype=int)
    for i in reversed(w):
        x = (J if i == 0 else J.T) @ x
    return x.sum()/3

@lru_cache(None)
def splits(w):
    n = len(w)
    out = []
    for k in range(2,n-1):
        for other in combinations(range(1,n),k-1):
            ids = {0,*other}
            out.append((tuple(w[i] for i in range(n) if i in ids),
                        tuple(w[i] for i in range(n) if i not in ids)))
    return out

@lru_cache(None)
def cumul(w):
    return raw(w)-sum(cumul(u)*raw(v) for u,v in splits(w))

def power_tail(j,n):
    if n%2 == 0:
        return zeta(b*n,j+1)
    return (-1)**j*2**(-b*n)*(zeta(b*n,(j+1)/2)-zeta(b*n,(j+2)/2))

for r in (4,16,64,256,1024,4096):
    N = r*r
    sig = np.sqrt(power_tail(r,2)-power_tail(N,2))
    powers = {n:(power_tail(r,n)-power_tail(N,n))/sig**n
              for n in range(2,4*K+1)}
    @lru_cache(None)
    def moment(w):
        if not w: return 1.
        if len(w)==1: return 0.
        return (powers[len(w)]*cumul(w) +
                sum(powers[len(u)]*cumul(u)*moment(v) for u,v in splits(w)))
    mu = np.array([moment((0,1)*n) for n in range(2*K+1)])
    ans = []
    for k in range(1,K+1):
        R = np.array([(-1)**i*comb(k+1,i+1)/((k+1)*factorial(i))
                      for i in range(k+1)])
        q = -R[1:]
        normpoly = np.r_[0,np.convolve(q,q)]
        xn2 = (mu[:len(normpoly)]@normpoly)/sig**2
        full2 = mu[:2*k+1]@np.convolve(R,R) + (2/3)*power_tail(N,2)*xn2
        # True D_j carry discrepancy on these trials is bounded by
        # ||x|| sum_{j>=r} c_j*2^(-2*3^j) <= 2||x||*2^(-2*3^r).
        ans.append((round(np.sqrt(full2),8),round(sig*np.sqrt(xn2),6)))
    print("r =",r,"N =",N,"(full tail residual, scaled input norm), k=1..3:",ans)
    moment.cache_clear()
```
