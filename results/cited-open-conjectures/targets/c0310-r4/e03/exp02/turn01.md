```python
from math import comb, factorial, gcd, lcm, log, prod
from fractions import Fraction
import numpy as np

def test(r, s, K):
    # Evaluate at t=Q*z so each normalized moment has integer coefficients.
    Q = lcm(*range(1, s + 2*r - 1))
    moments = {}
    for n in range(s, s + 2*r - 1):
        p = [1] + [0]*K
        for h in range(1, n + 1):
            w = (n + 1 - h)*(Q//h)
            for k in range(min(h, K), 0, -1):
                p[k] += w*p[k-1]
        moments[n] = p

    def matrix(fn):
        return np.array([[fn(i, j) for j in range(r)] for i in range(r)],
                        dtype=object)

    # Divide row i by (s+i)! and column j by j!. The constant matrix U
    # factors into two unit triangular Pascal matrices by Vandermonde.
    U = matrix(lambda i,j: comb(s+i+j, j))
    Li = matrix(lambda i,j: (-1)**(i-j)*comb(i,j) if j <= i else 0)
    Ri = matrix(lambda i,j: (-1)**(j-i)*comb(s+j,j-i) if i <= j else 0)
    Ui = Ri @ Li
    Id = np.eye(r, dtype=object)
    assert np.array_equal(Ui @ U, Id)
    d0 = prod(factorial(j)*factorial(s+j) for j in range(r))
    L = r*(r+s)
    raised = matrix(lambda i,j: U[i,j]*(s+i+j+1)*(s+i+j+2))
    purity = Fraction(int(np.trace(Ui @ raised)), L*(L+1))
    assert purity == Fraction(2*r+s, L+1)

    A = [Id] + [Ui @ matrix(lambda i,j: U[i,j]*moments[s+i+j][k])
                for k in range(1, K+1)]
    B, g, c = [Id], [0], [1]
    for m in range(1, K+1):
        C = A[m].copy()
        trace = m*int(np.trace(C))
        for j in range(1, m):
            if m == K:
                tr = int((B[m-j]*A[j].T).sum())
            else:
                E = B[m-j] @ A[j]
                C += E
                tr = int(np.trace(E))
            trace += j*tr
        if m < K:
            B.append(-C)
        g.append(trace)
        v, rem = divmod(sum(g[j]*c[m-j] for j in range(1,m+1)), m)
        assert rem == 0
        c.append(v)

    d = []
    for k, v in enumerate(c):
        dk, rem = divmod(v*d0, Q**k)
        assert rem == 0
        d.append(dk)
        if dk < 0:
            print("COUNTEREXAMPLE r,s,k,S,d_k =", r,s,k,L-r,dk, flush=True)
            raise SystemExit
    if (r,s) == (5,0):
        assert d[2] == 63355968
    if (r,s) in ((10,0),(24,0)):
        print("EXACT r,s,K,d_K/d0,d_K/d_(K-1) =", r,s,K,
              Fraction(d[-1],d0), Fraction(d[-1],d[-2]), flush=True)
    # Logs are for the displayed trend only; signs and comparisons are exact.
    scale = L*log(L)
    margins = [float(Fraction(factorial(j)*d[j], d0))/scale**j for j in (1,2,3)]
    print("r,s,K =", r,s,K, "positive =", sum(x>0 for x in d),
          "strict rises =", sum(a<b for a,b in zip(d,d[1:])),
          "purity =", purity, "scaled k!d_k/d0 (k=1,2,3) =",
          *(round(x,6) for x in margins), flush=True)

for r in (3,4,5,6,8,10,12,16,20,24):
    test(r, 0, r)
for q in (1,2):
    for r in (4,8,12,16,24):
        test(r, r**q, 4)
```
