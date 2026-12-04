```python
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np

def perturbations(a, L, p):
    # All zero-coefficient choices give the same polynomial.
    return [(0, 0)] + list(product(range(a + 1, L), range(1, p)))

def mul(f, g, p):
    h = np.zeros_like(f)
    for k in range(f.shape[1]):
        h[:, k:] += f[:, k:k+1] * g[:, :f.shape[1]-k]
    return h % p

def ranks(mat, p):
    # Rows are evaluated monomials; eliminate in t-adic order.
    A = mat.copy()
    idx = np.arange(len(A))
    inv = np.array([0] + [pow(x, -1, p) for x in range(1, p)], dtype=A.dtype)
    r = np.zeros(len(A), dtype=int)
    for k in range(A.shape[2]):
        col = A[:, :, k].copy()
        piv = (col != 0).argmax(axis=1)
        factor = inv[col[idx, piv]]
        r += factor != 0
        row = A[idx, piv, k:] * factor[:, None] % p
        A[:, :, k:] = (A[:, :, k:] - col[:, :, None] * row[:, None, :]) % p
    return r

omega = sorted((s for s in product(range(4), repeat=5)
                if sum(s) == 3 and 3 not in s[1:4]), reverse=True)
for r in (10, 11):
    s = omega[r-4]
    print("r, omega', H':", r, s, sum(s[i]*3**(3-i) for i in range(4)))

mons2 = list(combinations_with_replacement(range(5), 2))
mons3 = list(combinations_with_replacement(range(5), 3))
for L, target in [(14, 12), (16, 13)]:
    for p in (3, 5):
        cases = [(a,b,i,c,j,e) for a in (2,3) for b in range(a+1,8)
                 for i,c in perturbations(a,L,p) for j,e in perturbations(b,L,p)]
        hist, passed, forced, left = Counter(), Counter(), Counter(), Counter()
        examples = {}
        for start in range(0,len(cases),192):
            batch = cases[start:start+192]
            a,b,i,c,j,e = np.array(batch).T
            n = len(batch)
            z = np.arange(n)
            one,t,u,v = np.zeros((4,n,L), dtype=np.int16)
            one[:,0] = t[:,1] = 1
            u[z,a] = v[z,b] = 1
            u[z,i] += c
            v[z,j] += e
            X = np.stack((one,t,u,v,(mul(t,v,p)-mul(u,u,p))%p), axis=1)
            h1 = ranks(X,p)
            pairs = {(k,l):mul(X[:,k],X[:,l],p) for k,l in mons2}
            M = np.stack([mul(pairs[k,l],X[:,s],p) for k,l,s in mons3], axis=1)
            h3 = ranks(M,p)
            hist.update(zip(map(int,h1),map(int,h3)))
            for q in np.flatnonzero((h1 == 5) & (h3 <= target)):
                par = batch[q]
                key = (par[0],par[1],int(h3[q]))
                passed[key] += 1
                # A nonconstant degree-D polynomial parametrization agreeing
                # through t^(3D) forces every kernel cubic to contain its curve.
                D = next((D for D in range(1,(L-1)//3+1)
                          if not X[q,:,D+1:3*D+1].any()), None)
                if D is None:
                    left[key] += 1
                    examples.setdefault(key, [])
                    if len(examples[key]) < 4:
                        examples[key].append(par)
                else:
                    forced[D] += 1
        print("p,L,distinct jets:",p,L,len(cases))
        print("(linear rank,cubic rank):",sorted(hist.items()))
        print("nonhyperplane passes by (a,b,H3):",sorted(passed.items()))
        print("forced curves by degree:",sorted(forced.items()))
        print("remaining:",sorted(left.items()),"examples (a,b,i,lambda,j,mu):",examples,flush=True)
```
