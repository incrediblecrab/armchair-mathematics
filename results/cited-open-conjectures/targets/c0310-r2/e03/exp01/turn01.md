```python
from itertools import combinations
from math import factorial, prod

def exact(n, d):
    q, rem = divmod(n, d)
    assert rem == 0
    return q

def evaluate(r, grid, t):
    C = [prod(h + (n + 1 - h)*t for h in range(1, n + 1))
         for n in range(r + grid[-1])]
    A = [[C[i+j] for j in grid] for i in range(r)]
    prev = 1
    for i in range(r-1):
        pivot = A[i][i]
        assert pivot != 0
        for u in range(i+1, r):
            v = A[u][i]
            for j in range(i+1, r+2):
                A[u][j] = exact(pivot*A[u][j] - v*A[i][j], prev)
        prev = pivot
    det = A[-1][r-1]
    assert det != 0

    # For the original matrix [B | E], compute X = det(B) B^{-1} E.
    X = [[0, 0] for _ in range(r)] + [[-det, 0], [0, -det]]
    for i in reversed(range(r)):
        for b in range(2):
            X[i][b] = exact(det*A[i][r+b] -
                            sum(A[i][j]*X[j][b] for j in range(i+1, r)),
                            A[i][i])
    out = {}
    for p, q in combinations(range(1, r+1), 2):
        v = exact(X[p][0]*X[q][1] - X[p][1]*X[q][0], det)
        out[p, q] = v if (p+q) % 2 else -v
    return out

def interpolate(vals):
    # Newton forward differences at 0,...,D, then falling powers to ordinary powers.
    w, newton, fac = vals[:], [], 1
    for j in range(len(vals)):
        newton.append(exact(w[0], fac))
        w = [v-u for u, v in zip(w, w[1:])]
        fac *= j+1
    c = [newton[-1]]
    for j in reversed(range(len(newton)-1)):
        c = ([newton[j] - j*c[0]] +
             [c[i-1] - j*c[i] for i in range(1, len(c))] + [c[-1]])
    return c

def direct_coefficient(r, J, k):
    # Independent determinant of the selected columns in Z[t]/(t^(k+1)).
    one = [1] + [0]*k
    C = []
    for n in range(r + J[-1]):
        f = one[:]
        for h in range(1, n+1):
            f = [h*f[0]] + [h*f[z] + (n+1-h)*f[z-1] for z in range(1, k+1)]
        C.append(f)
    M = [[C[i+j] for j in J] for i in range(r)]
    prev = one
    for i in range(r-1):
        pivot = M[i][i]
        assert prev[0] != 0 and pivot[0] != 0
        for u in range(i+1, r):
            for j in range(i+1, r):
                f, g, h = M[u][j], M[u][i], M[i][j]
                quotient = []
                for z in range(k+1):
                    num = sum(pivot[v]*f[z-v] - g[v]*h[z-v] for v in range(z+1))
                    num -= sum(prev[v]*quotient[z-v] for v in range(1, z+1))
                    quotient.append(exact(num, prev[0]))
                M[u][j] = quotient
        prev = pivot
    return M[-1][-1][k]

for r, s, d in [(8,0,1), (12,0,1), (16,0,1), (8,0,2), (12,12,1)]:
    I = tuple(range(r))
    grid = tuple(s+d*j for j in range(r+2))
    Js = {(p,q): tuple(v for j,v in enumerate(grid) if j not in (p,q))
          for p,q in combinations(range(1,r+1), 2)}
    D = {key: sum(I)+sum(J) for key,J in Js.items()}
    vals = {key: [] for key in Js}
    for t in range(max(D.values())+1):
        for key, value in evaluate(r, grid, t).items():
            if t <= D[key]:
                vals[key].append(value)
    half_count = full_count = zeros = increasing = 0
    for key, J in Js.items():
        degree = D[key]
        c = interpolate(vals[key])
        assert c == c[::-1]
        assert c[0] == prod(factorial(j) for j in J)*prod(v-u for u,v in combinations(J,2))
        half = c[:degree//2+1]
        for k, ck in enumerate(half):
            if ck < 0:
                verified = direct_coefficient(r, J, k)
                assert verified == ck
                print("VERIFIED NEGATIVE:", "I =", I, "J =", J, "D =", degree,
                      "k =", k, "c_k =", verified, flush=True)
                raise SystemExit
        half_count += len(half)
        full_count += len(c)
        zeros += c.count(0)
        increasing += all(u < v for u,v in zip(half, half[1:]))
        if (r,s,d,key) == (8,0,1,(3,6)):
            print("Example:", "I =", I, "J =", J, "D =", degree,
                  "k =", degree//2, "c_k =", half[-1], flush=True)
    print((r,s,d), "minors =", len(Js), "degree range =", (min(D.values()), max(D.values())),
          "coefficients through midpoint =", half_count, "full coefficients =", full_count,
          "negative = 0; zeros =", zeros, "strictly increasing to midpoint =", increasing,
          flush=True)
```
