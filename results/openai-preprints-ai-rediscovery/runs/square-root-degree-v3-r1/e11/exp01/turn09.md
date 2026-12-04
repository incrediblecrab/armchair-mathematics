```python
from math import comb, lcm
from collections import Counter
import numpy as np

# Arity-free outer bound for the quintic Bernstein search, without building
# the 15 million pairs at the first costly step of restriction closure.
d = 5
N = 2**d
U = np.array([comb(d,i) for i in range(d+1)], dtype=np.int64)
W = np.array([[sum((-1)**(k-h)*comb(i,h)*comb(d-i,k-h)
                   for h in range(max(0,k-d+i),min(i,k)+1))
               for i in range(d+1)] for k in range(d+1)], dtype=np.int64)
T = np.array([[sum(3**(d-i-j+2*h)*comb(i,h)*comb(d-i,j-h)
                   for h in range(max(0,j-d+i),min(i,j)+1))
               for i in range(d+1)] for j in range(d+1)], dtype=np.int64)
D = lcm(*map(int,U))

# Given n active slots, test the exact layer capacities at arity n.
# Dummy inputs allow us to test any *upper bound* on the true active arity.
def choose(n,k):
    return comb(n,k) if 0 <= k <= n else 0
def capmat(n):
    return np.array([[choose(j,i)*choose(n-j,d-i)*(D//int(U[i]))
                      for i in range(d+1)] for j in range(n+1)], dtype=np.int64)
caps = {n:capmat(n) for n in range(d,81)}

# The reduced numerator c has integer entries by the integer bit-Newton
# expansion. Its Fourier level sums in units of 1/N are W @ c.
# Parseval gives sum_{k>0} |(Wc)_k| <= L=t(N-t), t=sum c.
# Inverting the transform gives |c_i| <= U_i*(t+L)/N.
# At either endpoint, the inward slope is signed sensitivity, at most
# d² by Markov on 2*g((1+x)/2)-1. These facts bound the entire search.
S = []
for t in range(1,N):
    L = t*(N-t)
    lim = int(U[2])*(t+L)//N
    p,q,r = np.meshgrid(np.arange(d*d+1),np.arange(d*d+1),
                        np.arange(-lim,lim+1),indexing='ij')
    p,q,r = p.ravel(),q.ravel(),r.ravel()
    for e in [0,1]:
        for h in [0,1]:
            c1 = d*e+(1-2*e)*p
            c4 = d*h+(1-2*h)*q
            c3 = t-e-h-c1-c4-r
            C = np.column_stack((np.full_like(p,e),c1,r,c3,c4,np.full_like(p,h)))
            V = np.abs(C @ W[1:].T)
            keep = V.sum(axis=1)<=L
            C,V = C[keep],V[keep]
            # Every relevant bit has influence >= 2^(1-d): its nonzero
            # derivative has degree <= d-1 and support fraction >= 2^(1-d).
            # Sum of influences = 4/N² sum k*energy_k for an indicator.
            nmax = np.maximum(d,2*(d*L - V @ np.arange(d-1,-1,-1))//N)
            for n in np.unique(nmax):
                A = C[nmax==n]
                H = A @ caps[n].T
                S.append(A[((H>=0)&(H<=D*comb(int(n),d))).all(axis=1)])

C = np.vstack(S+[np.zeros((1,d+1),dtype=np.int64),U[None,:]])
print("quintic arity-free candidate profiles",len(C))
# Degree elevation is multiplication of the homogeneous numerator by (X+Y)^b.
H = C @ T.T
for b in range(16):
    bad = np.min(H,axis=1)<0
    print("Bernstein degree",d+b,"profiles with a negative indicator ordinate",
          int(bad.sum()))
    if b==0:
        print("by mass numerator",sorted(Counter(map(int,C[bad].sum(axis=1))).items()))
        if bad.any():
            den = np.array([4**d*comb(d,j) for j in range(d+1)],dtype=np.int64)
            # Exact minimum: use a common denominator.
            scores = H*(lcm(*map(int,den))//den)
            i,j = np.unravel_index(scores.argmin(),scores.shape)
            from fractions import Fraction
            print("worst relaxed profile",tuple(map(int,C[i])),"j",j,
                  "ordinate",Fraction(int(H[i,j]),int(den[j])))
    if not bad.any(): break
    H = np.pad(H,((0,0),(1,0))) + np.pad(H,((0,0),(0,1)))
```
