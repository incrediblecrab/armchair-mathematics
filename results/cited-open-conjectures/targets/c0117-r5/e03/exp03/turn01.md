```python
from math import comb, factorial, prod

N = 129
fac = [factorial(s) for s in range(2*N + 1)]
H = 2*N - 1
B, W = [], []
for s in range(H + 1):
    c = [comb(s, j) for j in range(s + 1)]
    B.append([v*v for v in c])
    W.append([v*(v - (c[j-1] if j else 0)) for j, v in enumerate(c)])

# T_k(v) = sum_s u_k(s) v^s/(s!)^2 is Gessel's determinant, v=xy.
# Its entries can be written as mixed x,y derivatives of T_1(xy):
# the row and column scaling factors cancel in the determinant.
# Desnanot-Jacobi gives T_{k+1}T_{k-1} = T_k(T_k'+vT_k'')-v(T_k')^2.
# B and W are the resulting factorial-scaled convolution weights.
older = [1] + [0]*H
cur = [1]*(H + 1)
A = [[0]*(N + 1) for _ in range(N + 1)]
for k in range(1, N + 1):
    for s in range(1, N + 1):
        A[s][k] = cur[s] - older[s]
    if k == N:
        break
    nxt = []
    for s in range(len(cur) - 1):
        rhs = sum(w*cur[j]*cur[s+1-j] for j, w in enumerate(W[s]))
        nxt.append(rhs - sum(B[s][j]*older[j]*nxt[s-j] for j in range(1, s+1)))
    older, cur = cur, nxt

for s in range(1, N + 1):
    assert sum(A[s]) == fac[s] and all(v > 0 for v in A[s][1:s+1])
    assert not any(A[s][s+1:]) and A[s][1] == A[s][s] == 1
    assert A[s][2] == comb(2*s, s)//(s+1) - 1
    if s >= 2:
        assert A[s][s-1] == (s-1)**2

def coefficient(a, b, d):
    return sum(A[a][j]*A[b][d-j]
               for j in range(max(1, d-b), min(a, d-1)+1))

def improve(old, new):
    # Records start with E,D; compare E/D exactly.
    return new if old is None or new[0]*old[1] > old[0]*new[1] else old

global_peak = None
minimum = None
for r in (3, 4):
    peak = previous = None
    decreases = comparisons = 0
    positive = zero = negative = rescued = 0
    for b in range((48+r-1)//r, N//r + 1):
        s, k = r*b, b-r+1
        n = s-1
        F, rem = divmod(fac[s]*prod(fac[j] for j in range(r)),
                        prod(fac[b+j] for j in range(r)))
        assert rem == 0
        local = None
        for g in (2, 5, 9):
            m = n-g
            for i in range(1, m):
                d = i+k
                L, R = coefficient(m-1, n+1, d), coefficient(m, n, d)
                D, E = L-R, A[m-1][i]*F*F
                key = (r, k, g, m, n, i, d)
                if minimum is None or D < minimum[0]:
                    minimum = (D, key)
                if D > 0:
                    positive += 1
                    local = improve(local, (E, D, key, F))
                elif D == 0:
                    zero += 1
                else:
                    negative += 1
                    rescued += (D+E >= 0)
                    if negative == 1:
                        print("counterexample (r,k,g,m,n,i,d), L,R,D,E,D+E:",
                              key, L, R, D, E, D+E)
        if local is not None:
            peak = improve(peak, local)
            if previous is not None:
                comparisons += 1
                decreases += local[0]*previous[1] < previous[0]*local[1]
            previous = local
    print("r, positive, zero, negative, rescued:", r, positive, zero, negative, rescued)
    if peak is not None:
        print("peak E/D at (r,k,g,m,n,i,d); floor(D/E):", peak[2], peak[1]//peak[0])
        print("strict decreases in peak E/D with successive b:", decreases, "/", comparisons)
        global_peak = improve(global_peak, peak)
print("minimum D and its (r,k,g,m,n,i,d):", minimum)
if global_peak is not None:
    E, D, key, F = global_peak
    print("largest E/D among positive margins: (r,k,g,m,n,i,d), F, E, D, D+E")
    print(key, F, E, D, D+E, sep="\n")
```
