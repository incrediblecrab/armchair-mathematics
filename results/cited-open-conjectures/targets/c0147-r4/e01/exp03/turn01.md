```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import factorial, prod
import numpy as np

def partitions(n, cap):
    if n == 0:
        yield ()
    else:
        for i in range(min(n, cap), 0, -1):
            for tail in partitions(n-i, i):
                yield (i,) + tail

@cache
def chi(lam, rho):
    if not rho:
        return int(not lam)
    r, L = rho[0], len(lam)
    beta = tuple(a + L-1-i for i, a in enumerate(lam))
    ans = 0
    for i, b in enumerate(beta):
        c = b-r
        if c < 0 or c in beta:
            continue
        sign = (-1)**sum(c < x < b for x in beta)
        new = sorted(beta[:i] + (c,) + beta[i+1:], reverse=True)
        shape = tuple(x for j, y in enumerate(new) if (x := y-L+1+j))
        ans += sign * chi(shape, rho[1:])
    return ans

def ldlt(A):
    B = [[F(x) for x in row] for row in A]
    m = len(B)
    for j in range(m):
        d = B[j][j]
        assert d > 0
        col = [row[j] for row in B]
        for i in range(j+1, m):
            if col[i]:
                t = col[i]/d
                B[i][j] = t
                for l in range(j+1, i+1):
                    B[i][l] -= t*col[l]
    return B

def solve(B, rhs):
    m = len(B)
    x = []
    for i in range(m):
        x.append(rhs[i] - sum(B[i][j]*x[j] for j in range(i)))
    x = [v/B[i][i] for i, v in enumerate(x)]
    for i in reversed(range(m)):
        x[i] -= sum(B[j][i]*x[j] for j in range(i+1, m))
    return x

for mu in [(5,4,2,1), (5,4,3,1)]:
    n = sum(mu)
    R = list(partitions(n,n))
    S = sorted(lam for lam in R if all(sum(lam[:i]) <= sum(mu[:i])
                                        for i in range(1,len(mu)+1)))
    assert S[-1] == mu
    X = np.array([[chi(lam,rho) for rho in R] for lam in S], dtype=object)
    class_size = [factorial(n)//prod(r**m * factorial(m)
                  for r,m in Counter(rho).items()) for rho in R]
    def gram(w):
        return (X * np.array(w,dtype=object)) @ X.T
    assert np.array_equal(gram(class_size), factorial(n)*np.eye(len(S),dtype=object))
    for k in (3,4,5):
        w = [c*k**(n-len(rho)) for c,rho in zip(class_size,R)]
        a = [(1-k*k)*sum(r*r for r in rho) for rho in R]
        b = [5*y*y + 2*(k**4-1)*sum(r**4 for r in rho) for y,rho in zip(a,R)]
        # Gram layers scaled by 1, 24, 5760, after dropping the common exponential.
        G0,G1,G2 = (gram(weights)[:-1,:] for weights in
                    (w, [c*y for c,y in zip(w,a)], [c*y for c,y in zip(w,b)]))
        B = ldlt(G0[:,:-1].tolist())
        def extend(rhs, top):
            return np.array(solve(B,rhs) + [F(top)], dtype=object)
        x0 = extend(-G0[:,-1], 1)
        x1 = extend(-(G1 @ x0), 0)
        x2 = extend(-(G2 @ x0) - 10*(G1 @ x1), 0)
        assert not any(G0 @ x0)
        assert not any(G0 @ x1 + G1 @ x0)
        assert not any(G0 @ x2 + 10*(G1 @ x1) + G2 @ x0)

        h = [row-j + k*(1+sum(s >= j for s in mu[i+1:]))
             for i,row in enumerate(mu) for j in range(1,row+1)]
        H, D = prod(h), sum(c-1 for c in h)
        A = sum(c*c-1 for c in h)
        C = 5*A*A - 2*sum(c**4-1 for c in h)
        moments = list(zip(H*x0, H*(x1+A*x0)/12,
                           H*(x2+10*A*x1+C*x0)/240))
        det = [m0*m4-m2*m2 for m0,m2,m4 in moments]
        bad = [i for i,ms in enumerate(moments) if min(*ms,det[i]) < 0]
        print("mu,k,D,count:", mu,k,D,len(S),
              "flagged:",len(bad),
              "all-zero jets:",sum(not any(ms) for ms in moments),
              "strict determinants:",sum(d>0 for d in det), flush=True)
        for i in bad:
            print("FLAG", S[i], "M0,M2,M4:", *moments[i], "det:", det[i])
        ratio,i = min((m0*m4/(m2*m2),i)
                      for i,(m0,m2,m4) in enumerate(moments) if m2>0)
        print("min M0*M4/M2^2:",ratio,"lambda:",S[i],
              "M0,M2,M4:",*moments[i], "det:",det[i], flush=True)
```
