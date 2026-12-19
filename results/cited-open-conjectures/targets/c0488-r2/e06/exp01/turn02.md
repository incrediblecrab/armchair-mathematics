```python
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np
import sympy as sp

x = sp.symbols("x0:4")
triples = list(combinations_with_replacement(range(4), 3))
mons = [x[i]*x[j]*x[k] for i,j,k in triples]
C = np.zeros((10,20), dtype=int)
for n,ijk in enumerate(triples):
    C[sum(ijk),n] = 1  # [1:s:s^2:s^3] on the hyperplane

def perturb(a,L,p):
    return [(0,0)] + list(product(range(a+1,L),range(1,p)))

def rref(A,p):
    A = A.copy() % p
    piv = []
    for j in range(A.shape[1]):
        k = len(piv)
        opts = np.flatnonzero(A[k:,j])
        if not len(opts):
            continue
        i = k + opts[0]
        A[[k,i]] = A[[i,k]]
        A[k] = A[k] * pow(int(A[k,j]),-1,p) % p
        factors = A[:,j].copy()
        factors[k] = 0
        A = (A - factors[:,None]*A[k]) % p
        piv.append(j)
    return A,piv

def projective_dim(G):
    supports = [sum(1<<j for j,e in enumerate(g.LM(order=G.order).exponents) if e)
                for g in G.polys]
    return max(mask.bit_count()-1 for mask in range(16)
               if all((mask & s) != s for s in supports))

for L,target in [(14,12),(16,13)]:
    for p in (3,5):
        hplanes = 0
        results = Counter()
        for a in (2,3):
            for b in range(a+1,8):
                for (i,c),(j,e) in product(perturb(a,L,p),perturb(b,L,p)):
                    w = [0]*L
                    for k,vv in [(b+1,1),(j+1,e),(2*a,-1),(a+i,-2*c),(2*i,-c*c)]:
                        if k<L:
                            w[k] += vv
                    # w has order >a, so hyperplanarity is exactly w = eta*v.
                    eta = w[b] % p
                    w[b] -= eta
                    w[j] -= eta*e
                    if any(z % p for z in w):
                        continue
                    hplanes += 1
                    X = np.zeros((4,L), dtype=int)
                    X[0,0] = X[1,1] = X[2,a] = X[3,b] = 1
                    X[2,i] += c
                    X[3,j] += e
                    M = np.column_stack([np.convolve(np.convolve(X[s],X[t])[:L],
                                                      X[u])[:L] % p for s,t,u in triples])
                    R,piv = rref(M,p)
                    h = len(piv)
                    if h>target:
                        continue
                    free = sorted(set(range(20))-set(piv))
                    K = np.zeros((20,len(free)),dtype=int)
                    K[free,np.arange(len(free))] = 1
                    K[piv,:] = -R[:h,free] % p
                    assert not (M @ K % p).any()
                    eq = [eta*x[0]*x[3]-x[1]*x[3]+x[2]**2]
                    eq.extend(sum(int(v)*m for v,m in zip(col,mons) if v) for col in K.T)
                    G = sp.groebner(eq,*x,modulus=p,order='grevlex')
                    dim = projective_dim(G)
                    contains_twisted_cubic = (eta == 0 and not (C @ K % p).any())
                    results[h,dim,contains_twisted_cubic] += 1
        print("p,L:",p,L,"hyperplane jets:",hplanes,
              "(H3, projective base dimension on Q, contains standard twisted cubic):",
              sorted(results.items()),flush=True)
```
