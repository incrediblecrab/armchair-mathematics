```python
from math import comb, factorial, lcm, prod
from fractions import Fraction
from time import monotonic
import numpy as np

start = monotonic()

def scan(R, s, K):
    Lmax = R + int(s == 0 and R % 2 == 0)
    nmax = s + 2*Lmax
    B = lcm(*range(1, nmax + 1))
    facts = [factorial(i) for i in range(nmax + 1)]
    powers = [B**k for k in range(K + 1)]

    # H_ij = m_{s+i+j}(Bt)/(i! (s+j)!).  Every leading determinant
    # has constant term 1, so truncated inversion uses only integers.
    moments = []
    for n in range(nmax + 1):
        a = [1] + [0]*K
        for h in range(1, n + 1):
            v = (B//h)*(n+1-h)
            for k in range(min(h, K), 0, -1):
                a[k] += v*a[k-1]
        moments.append(a)
    H = [np.array([[comb(s+i+j, i)*moments[s+i+j][k]
                    for j in range(Lmax+1)] for i in range(Lmax+1)], dtype=object)
         for k in range(K+1)]

    def mul(x, y, op=lambda a,b: a*b):
        return [sum(op(x[j], y[k-j]) for j in range(k+1)) for k in range(K+1)]

    def restore(x, L, P, Q, k):
        factor = (prod(facts[i] for i in range(L+1) if i not in P) *
                  prod(facts[s+j] for j in range(L+1) if j not in Q))
        c, rem = divmod(int(x)*factor, powers[k])
        assert rem == 0
        return c

    det = [1] + [0]*K
    X = [np.empty((0,0), dtype=object) for _ in det]
    nminors = ncoeff = nzero = 0

    def check(values, degrees, holes, L):
        nonlocal nminors, ncoeff, nzero
        nminors += len(degrees)
        for k, row in enumerate(values):
            valid = k <= degrees
            assert np.all(row[~valid] == 0)
            ncoeff += int(valid.sum())
            nzero += int(np.count_nonzero(row[valid] == 0))
            bad = np.flatnonzero(row < 0)
            if bad.size:
                j = int(bad[0])
                P, Q = holes(j)
                print("NEGATIVE (L,s,P,Q,k,coefficient):",
                      (L,s,P,Q,k,restore(row[j],L,P,Q,k)), flush=True)
                return False
        return True

    for L in range(Lmax+1):
        u = [a[:L,L] for a in H]
        v = [a[L,:L] for a in H]
        z = mul(X, u, np.matmul)
        w = mul(v, X, np.matmul)
        vz = mul(v, z, np.dot) if L else [0]*(K+1)
        d = [H[k][L,L] - vz[k] for k in range(K+1)]
        assert d[0] == 1
        e = [1]
        for k in range(1, K+1):
            e.append(-sum(d[j]*e[k-j] for j in range(1,k+1)))
        det = mul(det, d)
        g, f = mul(e, z), mul(e, w)
        Y = [np.empty((L+1,L+1), dtype=object) for _ in det]
        for k in range(K+1):
            corner = X[k].copy()
            for j in range(k+1):
                corner += np.multiply.outer(g[j], w[k-j])
            Y[k][:L,:L] = corner
            Y[k][:L,L], Y[k][L,:L], Y[k][L,L] = -g[k], -f[k], e[k]
        X = Y

        if 2 <= L <= R:
            q, p = np.tril_indices(L, k=-1)
            p, q = p+1, q+1
            sign = 1 - 2*((p+q) % 2)
            vals = mul(det, [sign*x[q,p] for x in X])
            deg = L*(s+L+1) - p - q
            if not check(vals, deg, lambda j: ((int(p[j]),),(int(q[j]),)), L):
                return False
            if s == 0 and L == 2:
                assert [restore(v[0], L, (1,), (2,), k) for k,v in enumerate(vals[:4])] == [4,19,19,4]
            if s == 0 and L in (20, 40, R):
                j = int(np.flatnonzero((p == L-2) & (q == L))[0])
                print("one-sided (r,p,q,k), exact c_k/c_0:",
                      (L,L-2,L,1), Fraction(vals[1][j], B*vals[0][j]), flush=True)

        r = L-1
        if s == 0 and 2 <= r <= R and r % 2 == 0:
            P, Q = (r,r+1), (r//2,r//2+1)
            i,j = Q
            a,b = P
            h = mul([x[i,a] for x in X], [x[j,b] for x in X])
            h2 = mul([x[i,b] for x in X], [x[j,a] for x in X])
            sign = (-1)**(sum(P)+sum(Q))
            vals = mul(det, [sign*(c-f) for c,f in zip(h,h2)])
            if not check([np.array([v],dtype=object) for v in vals], np.array([r*r]),
                         lambda _: (P,Q), L):
                return False
            if r == 4:
                assert restore(vals[5], L, P, Q, 5) == 39418434232

        if monotonic()-start > 235:
            break

    print("s, max single r, max even double r, k limit, minors, low coefficients, zeros, negatives:",
          (s,min(R,L),2*(max(0,L-1)//2) if s == 0 else None,K,nminors,ncoeff,nzero,0),
          "elapsed:", round(monotonic()-start,1), flush=True)
    return True

for R,s,K in [(60,0,8), (60,1,8), (60,4,8), (60,12,8), (60,32,8), (48,96,6)]:
    if not scan(R,s,K) or monotonic()-start > 235:
        break
```
