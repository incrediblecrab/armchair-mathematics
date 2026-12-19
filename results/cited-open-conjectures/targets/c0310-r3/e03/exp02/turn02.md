```python
from math import factorial, prod

def entry(n, K):
    p = [1] + [0]*min(n, K)
    for h in range(1, n+1):
        for k in range(min(h, K), 0, -1):
            p[k] = h*p[k] + (n+1-h)*p[k-1]
        p[0] *= h
    return p

def mul(a, b, top):
    v = [0]*(top+1)
    for i, x in enumerate(a[:top+1]):
        for j, y in enumerate(b[:top+1-i]):
            v[i+j] += x*y
    return v

def minor(J, K):
    r = len(J)
    f = {n: entry(n, K) for n in {i+j for i in range(r) for j in J}}
    A = [[f[i+j] for j in J] for i in range(r)]
    prev = [1]
    for s in range(r-1):
        piv = A[s][s]
        assert prev[0] > 0 and piv[0] > 0
        for i in range(s+1, r):
            for j in range(s+1, r):
                # New bordered minor has rows (0,...,s,i), columns (*J[:s+1],J[j]).
                deg = s*(s+1)//2 + i + sum(J[:s+1]) + J[j]
                top = min(K, deg//2)
                u = [x-y for x, y in zip(mul(piv, A[i][j], top),
                                         mul(A[i][s], A[s][j], top))]
                q = []
                for k in range(top+1):
                    x, rem = divmod(u[k], prev[0])
                    assert rem == 0
                    q.append(x)
                    for h in range(1, min(len(prev), top-k+1)):
                        u[k+h] -= x*prev[h]
                # Each bordered minor is homogeneous and symmetric in a,b.
                A[i][j] = [q[min(k, deg-k)] for k in range(min(K, deg)+1)]
        prev = piv
    H = A[-1][-1]
    assert H[0] == prod(factorial(j) for j in J)*prod(
        y-x for i,x in enumerate(J) for y in J[i+1:])
    return H

def integer_det(A):
    prev = 1
    for s in range(len(A)-1):
        p = A[s][s]
        for i in range(s+1, len(A)):
            for j in range(s+1, len(A)):
                A[i][j], rem = divmod(p*A[i][j] - A[i][s]*A[s][j], prev)
                assert rem == 0
        prev = p
    return A[-1][-1]

J = (110, 111, 118, 119, 126)
H = minor(J, 11)
print("Rank 5 independent elimination: floor(H[11]/H[0]) =", H[11]//H[0],
      "; floor(H[11]/H[10]) =", H[11]//H[10], flush=True)

for d,g in [(6,8), (16,16)]:
    J = tuple(d+j*g+h for j in range(6) for h in (0,1))
    D = 66 + sum(J)
    K = D//2
    low = minor(J, K)
    H = [low[min(k, D-k)] for k in range(D+1)]
    # At t=2 the defining product runs from n+2 to 2n+1.
    N = J[-1]+11
    at2 = [factorial(2*n+1)//factorial(n+1) for n in range(N+1)]
    assert sum(x << k for k,x in enumerate(H)) == integer_det(
        [[at2[i+j] for j in J] for i in range(12)])
    neg = [k for k,x in enumerate(H) if x < 0]
    print("d,g,J,D =", d,g,J,D, flush=True)
    print("positive, zero, negative =", sum(x > 0 for x in H), H.count(0), len(neg),
          "; strictly increasing steps through middle =",
          sum(x < y for x,y in zip(low,low[1:])), "of", K, flush=True)
    if low[-2] > 0:
        print("floor(10^6 * H[middle]/H[middle-1]) =",
              10**6*low[-1]//low[-2], flush=True)
    if neg:
        k = neg[0]
        print("Witness: I=0..11, J=", J, "a,b exponents=", (D-k,k),
              "exact coefficient=", H[k], flush=True)
```
