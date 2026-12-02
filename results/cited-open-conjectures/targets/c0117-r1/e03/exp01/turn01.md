```python
from math import comb, factorial
from fractions import Fraction

def run():
    N, K = 129, 128
    H = N + K - 1
    fact = [factorial(s) for s in range(H + 1)]
    sq, weight = [], []
    for s in range(H + 1):
        c = [comb(s, i) for i in range(s + 1)]
        sq.append([v*v for v in c])
        weight.append([v*(v - (c[i-1] if i else 0)) for i, v in enumerate(c)])

    # For Gessel's determinants F_k(z), z=x^2, the Jacobi identity gives
    # F_{k-1} F_{k+1} = F_k (z F_k')' - z (F_k')^2.
    # Store (s!)^2 [z^s] F_k. Each step consumes one degree of precision.
    prev = [1] + [0]*H
    cur = [1]*(H + 1)
    P = [[0]*(s + 1) for s in range(N + 1)]
    P[0][0] = 1
    for k in range(1, K + 1):
        for s in range(k, N + 1):
            P[s][k] = cur[s] - prev[s]
        if k == K:
            break
        nxt = []
        for s in range(len(cur) - 1):
            rhs = sum(w*cur[i]*cur[s+1-i] for i, w in enumerate(weight[s]))
            nxt.append(rhs - sum(sq[s][i]*prev[i]*nxt[s-i] for i in range(1, s+1)))
        prev, cur = cur, nxt

    P[N][N] = 1  # Only the identity has LIS 129.
    assert len(cur) == N + 1 and cur[N] == fact[N] - 1
    assert P[4] == [0, 1, 13, 9, 1]
    for s, row in enumerate(P):
        assert sum(row) == fact[s], s
        if s:
            assert row[0] == 0 and min(row[1:]) == row[1] == row[-1] == 1
            assert sum(row[:3]) == comb(2*s, s)//(s+1), s
    print("Factorial row totals verified for sizes 0..129.", flush=True)

    width = ((fact[N]**2).bit_length() + 7)//8
    packed = [int.from_bytes(b''.join(v.to_bytes(width, 'little') for v in row), 'little')
              for row in P]

    def direct(i, j, d):
        return sum(P[i][t]*P[j][d-t] for t in range(max(0, d-j), min(i, d)+1))

    def show(record):
        if record is None:
            return None
        a, b, m, n, d = record
        return (m, n, d, str(Fraction(a, b)))

    pairs = positive = interior_zero = endpoint_zero = below_support = 0
    above_shoulder = large_gap = 0
    best = least_diff = first_interior_zero = None
    for n in range(51, 129):
        row_best = None
        # isqrt(16*n) = floor(4*sqrt(n)), including at perfect squares.
        from math import isqrt
        shoulder = isqrt(16*n) + 16
        for m in range(3, n+1):
            pairs += 1
            top = m+n
            length = (top+1)*width
            lhs = (packed[m-1]*packed[n+1]).to_bytes(length, 'little')
            rhs = (packed[m]*packed[n]).to_bytes(length, 'little')
            for d in range(top+1):
                off = d*width
                a = int.from_bytes(lhs[off:off+width], 'little')
                b = int.from_bytes(rhs[off:off+width], 'little')
                if a < b:
                    aa, bb = direct(m-1, n+1, d), direct(m, n, d)
                    assert (aa, bb) == (a, b)
                    print("COUNTEREXAMPLE (m,n,d), direct L, direct R, D:",
                          (m,n,d), aa, bb, aa-bb)
                    return
                if d < 2:
                    assert a == b == 0
                    below_support += 1
                elif d in (2, top):
                    assert a == b == 1
                    endpoint_zero += 1
                else:
                    assert b > 0
                    above_shoulder += d > shoulder
                    large_gap += n-m >= 5
                    if a == b:
                        interior_zero += 1
                        if first_interior_zero is None:
                            first_interior_zero = (m,n,d)
                    else:
                        positive += 1
                        if least_diff is None or a-b < least_diff[0]:
                            least_diff = (a-b,m,n,d)
                    if row_best is None or a*row_best[1] < row_best[0]*b:
                        row_best = (a,b,m,n,d)
        if best is None or row_best[0]*best[1] < best[0]*row_best[1]:
            best = row_best
        if n in (51, 80, 100, 128):
            print("Minimum interior L/R at this n (m,n,d,ratio):", show(row_best), flush=True)

    assert positive + interior_zero == sum(m+n-3 for n in range(51,129) for m in range(3,n+1))
    print("Pairs, positive interior, zero interior, zero endpoints, zeros below support:",
          pairs, positive, interior_zero, endpoint_zero, below_support)
    print("Interior coefficients above shoulder; interior coefficients at gap >= 5:",
          above_shoulder, large_gap)
    print("First interior zero:", first_interior_zero)
    print("Least positive (D,m,n,d):", least_diff)
    print("Global minimum interior (m,n,d,L/R):", show(best))
    a,b,m,n,d = best
    assert (a,b) == (direct(m-1,n+1,d), direct(m,n,d))
    print("Direct convolution at global minimum: L, R, D =", a, b, a-b)

run()
```
