```python
from math import comb, factorial

S, K = 240, 5
L = 2*S
choose = [[comb(i, j) for j in range(i+1)] for i in range(L+1)]
bessel = [[choose[t][(t-e)//2] if t >= e and (t-e)%2 == 0 else 0
           for t in range(L+1)] for e in range(K)]

# Gessel determinant in exponential coefficients: F[t] = t! [z^t] F(z).
minor = {0: [1] + [0]*L}
for mask in range(1, 1 << K):
    cols = [j for j in range(K) if mask >> j & 1]
    r = len(cols)
    parity = (sum(cols) - r*(r-1)//2) % 2
    out = [0]*(L+1)
    for pos, j in enumerate(cols):
        f = minor[mask ^ (1 << j)]
        e = abs(r-1-j)
        g = bessel[e]
        sign = (-1)**(r-1-pos)
        for t in range(parity, L+1, 2):
            row = choose[t]
            out[t] += sign*sum(row[i]*g[i]*f[t-i] for i in range(e, t+1, 2))
    minor[mask] = out

U = [[1] + [0]*S]
for k in range(1, K+1):
    row = minor[(1 << k)-1]
    assert all(row[2*s] % choose[2*s][s] == 0 for s in range(S+1))
    U.append([row[2*s] // choose[2*s][s] for s in range(S+1)])
assert all(U[1][s] == 1 and U[2][s] == choose[2*s][s]//(s+1)
           for s in range(S+1))
assert all(U[k][s] == factorial(s) for k in range(1, K+1) for s in range(k+1))
A = [[0]*(S+1)] + [[x-y for x, y in zip(U[k], U[k-1])] for k in range(1, K+1)]
assert all(x >= 0 for row in A for x in row)

def H(row, s):
    return row[s]*row[s+2] - row[s+1]**2

start = {1: 1}
scale = 1000
for k in range(2, K+1):
    u, v, a = U[k], U[k-1], A[k]
    b = k*k*(k-1)**2
    for N in range(k, S-2):
        h = H(u, N)
        c = h + H(v, N) - H(a, N)
        if h > c > 0 and H(u, N+1) >= b*h:
            break
    else:
        raise RuntimeError(("no column anchor", k, S))
    bad = [s for s in range(k, N+1) if H(a, s) <= 0]
    t = 1+max(bad, default=k-1)
    assert a[t] > 0 and all(H(a,s) > 0 for s in range(t, N+1))
    start[k] = t
    print("COLUMN k,b,N,t,last_nonpositive, floor(1000 H/C), floor(1000 Hnext/H):",
          k, b, N, t, bad[-1:] or None, scale*h//c, scale*H(u,N+1)//h)

for d in (5, 6):
    k = d-1
    B = (k-1)**2
    M = 1 + max(start[j] for j in range(1, k+1))
    # p(s,j) multiplies U_j on expanding the convolution with P_s.
    def p(s,j):
        return A[d-j][s] - A[d-j-1][s]
    def bound(m):
        return sum(j*j*abs(p(m-1,j)) + abs(p(m,j)) for j in range(1,k))
    bounds = [(bound(m),m) for m in range(3,M)]
    C,mstar = max(bounds)
    u = U[k]
    for T in range(M, S):
        delta = u[T+1]-u[T]
        if u[T+1] >= B*u[T] and delta > C*B**T:
            break
    else:
        raise RuntimeError(("no small-m tail anchor",d,C,S))
    pos, zeros, neg = 0, [], []
    least = None
    for m in range(3,M):
        for n in range(m,T):
            D = sum(A[d-j][m-1]*A[j][n+1] - A[d-j][m]*A[j][n]
                    for j in range(1,k+1))
            expanded = sum(p(m-1,j)*U[j][n+1] - p(m,j)*U[j][n]
                           for j in range(1,k+1))
            assert D == expanded
            if D > 0:
                pos += 1
                if least is None or D < least[0]:
                    least = (D,m,n)
            elif D == 0:
                zeros.append((m,n))
            else:
                neg.append((m,n,d,D))
    print("DEGREE d,M,B,C,argmax_m,T, floor(1000 Unext/U), floor(1000 delta/(C B^T)):",
          d,M,B,C,mstar,T,scale*u[T+1]//u[T],scale*delta//(C*B**T))
    print("BOUNDS (C_m,m):", bounds)
    print("PREFIX positives,zeros,negatives,least_positive(D,m,n):",pos,zeros,neg[:3],least)
    if neg:
        break
```
