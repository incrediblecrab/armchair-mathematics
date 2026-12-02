```python
from math import comb, prod

def gamma(r, p, m):
    Q = {(0, 0): 1}
    def q(n, j):
        return Q.get((n, j), 0)
    for n in range(1, r + 1):
        for j in range(n + 1):
            Q[n, j] = q(n-1, j-1) + p**j * q(n-1, j)
    N = [q(r,j) - m*q(r-1,j-1) + (m-1)*q(r-2,j-2) for j in range(r)]
    full = (1 << (r-1)) - 1
    h = [1]
    for mask in range(1, full + 1):
        T = [j for j in range(1, r) if mask & (1 << (j-1))]
        h.append(N[T[-1]] * prod(q(j,i) for i,j in zip(T,T[1:])))
    for i in range(r-1):
        bit = 1 << i
        for mask in range(full + 1):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    g = [0] * ((r-1)//2 + 1)
    for S in range(full + 1):
        if not (S & 1 or S & (S << 1)):
            g[S.bit_count()] += h[full ^ S]
    return g

def discriminant_rows(L, R):
    # Coefficients in t of disc_y(sum_i (L_i+t R_i)y^(d-i)).
    terms = ([(1,(1,1)), (-4,(0,2))] if len(L) == 3 else
             [(1,(1,1,2,2)), (-4,(0,2,2,2)), (-4,(1,1,1,3)),
              (-27,(0,0,3,3)), (18,(0,1,2,3))])
    out = [0] * (len(terms[0][1]) + 1)
    for c, indices in terms:
        a = [c]
        for i in indices:
            b = [0] * (len(a) + 1)
            for k, v in enumerate(a):
                b[k] += v*L[i]
                b[k+1] += v*R[i]
            a = b
        out = [u+v for u,v in zip(out,a)]
    return out

def newton(values):
    coeffs = []
    while values:
        coeffs.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return coeffs

for r in (6, 7):
    e = 2 if r == 6 else 4
    # A projective flag count has p-degree <= binom(r,2). The correction
    # (p-1)*[r-1 choose j-1] still has degree <= j*(r-j) for j<r.
    bound = e * comb(r, 2)
    samples = []
    for p in range(2, bound + 4):
        L, R = gamma(r,p,1), gamma(r,p,p-1)
        samples.append(L + R + discriminant_rows(L,R))
        if p in (2,3):
            print("r,p", (r,p), "endpoint gammas", L,R,
                  "discriminant t-coefficients", samples[-1][2*len(L):])
    ng = len(L)
    for j, values in enumerate(zip(*samples)):
        c = newton(list(values))
        assert c[-1] == 0
        degree = max((i for i,v in enumerate(c) if v), default=-1)
        name = (("left gamma",j) if j < ng else
                ("right gamma",j-ng) if j < 2*ng else
                ("discriminant t-row",j-2*ng))
        print(r, name, "degree", degree, "constant", c[0],
              "min through degree", min(c[:degree+1], default=0),
              "negative Newton indices", [i for i,v in enumerate(c) if v<0])
```
