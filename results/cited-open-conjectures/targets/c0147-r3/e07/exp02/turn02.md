```python
from fractions import Fraction
from itertools import permutations

def mul_z(A, B, b):
    return [sum(A[i] * B[j-i] for i in range(j+1)) for j in range(b+1)]

def kernel_component(theta, n, b, I):
    # Jacobi-Trudi for s_theta(1,Q,z,Qz), exact modulo z^(b+1).
    def h(d):
        return [I[j+1] * I[d-j+1] if j <= d else 0 for j in range(b+1)]

    F = [0] * (b+1)
    for p in permutations(range(3)):
        inv = sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
        A, B, C = (h(theta[i]-i+p[i]) for i in range(3))
        term = mul_z(mul_z(A, B, b), C, b)
        F = [v + (-1)**inv * w for v, w in zip(F, term)]

    # Extract the P_(n-b,b)(1,z) component in the reproducing kernel of (2.1).
    for i in range(b):
        w = Fraction(F[i], I[n-2*i+1])
        for j in range(i+1, b+1):
            F[j] -= w * I[j-i+1] * I[n-i-j+1]
    return F[b]

for N in (2, 3, 4):
    n, b = 13*N, 3*N
    H = (109*N*N + 25*N)//2
    for Q in range(2, H+3):
        I = [0]
        for _ in range(n+4):
            I.append(1 + Q*I[-1])
        f = kernel_component((6*N, 6*N, N), n, b, I)
        norm = kernel_component((10*N, 3*N, 0), n, b, I)
        assert norm != 0
        # The proposed all-degree identity after cancelling the cell product L.
        assert (f * I[7*N+1] * I[3*N+1] * I[10*N+3]
                == norm * Q**(4*N) * I[N+1] * I[2*N+1] * I[9*N+3]), (N,Q)
    print("Independent exact kernel evaluations: N, degree bound, distinct points:",
          N, H, H+1)

def prefix(factors, D):
    v = [1] + [0]*D
    for r in factors:
        w = []
        total = 0
        for i, a in enumerate(v):
            total += a
            if i >= r:
                total -= v[i-r]
            w.append(total)
        v = w
    return v

for N in (2, 3, 4, 8, 16, 32, 64, 128):
    cells = [width-j + 2*(1 + int(row == 0 and j <= 3*N))
             for row, width in enumerate((10*N, 3*N)) for j in range(1, width+1)]
    factors = cells.copy()
    for r in (7*N+1, 3*N+1, 10*N+3):
        factors.remove(r)
    factors.extend((N+1, 2*N+1, 9*N+3))
    assert len(factors) == 13*N and min(factors) >= 2
    H = (109*N*N + 25*N)//2
    assert 4*N + sum(r-1 for r in factors) == H-4*N
    D = 2*N+1
    L, P = prefix(cells, D), prefix(factors, D)
    differences = [P[t]-L[t]+(L[t-N-1] if t >= N+1 else 0) for t in range(D+1)]
    assert differences == [0]*D + [-1]
    if N == 2:
        print("N=2, coefficients from d=4N to 6N+1:", P)
print("Product agrees with the proposed window through 6N; first discrepancy is -1 at 6N+1.")
```
