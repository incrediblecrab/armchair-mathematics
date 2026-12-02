```python
from math import comb
from itertools import accumulate
import sympy as sp

R = 24
t = sp.symbols("t")

def gammas(m, R):
    B, V = [1], [[1]]
    for r in range(1, R + 1):
        a = 1 + (r - 1)*m
        B = [a*v + w for v, w in zip(B + [0], [0] + B)]
        delta = [0]*(r + 1)
        for j in range(r - 1):
            # Multiply V_j by B_rj times (x + ... + x^(r-j-1)).
            for k, v in enumerate(V[j]):
                w = B[j]*v
                delta[k + 1] += w
                delta[k + r - j] -= w
        V.append(list(accumulate(delta))[:r])
        H = V[r].copy()
        for j in range(r):
            for k, v in enumerate(V[j]):
                H[k] += B[j]*v
        assert H == H[::-1] and H[0] == B[0]
        n, g = r - 1, []
        for k in range(n//2 + 1):
            g.append(H[k] - sum(g[i]*comb(n - 2*i, k - i) for i in range(k)))
        yield r, g

def minors(g):
    # f(z)=z^d G(1/z). Descending-power Bezout matrix of f and f'.
    # Its leading k-minor is g[0]^(2k) times the leading Hermite k-minor:
    # f(z)/(z-lambda) has descending coefficients triangular in lambda
    # with diagonal g[0]. Thus the clearing factor is strictly positive.
    d = len(g) - 1
    A = [[0]*d for _ in range(d)]
    for i in range(d):
        for j in range(d):
            A[i][j] = (d-j)*g[i]*g[j]
            if i:
                A[i][j] -= (d-i+1)*g[i-1]*g[j+1]
                if j+1 < d:
                    A[i][j] += A[i-1][j+1]
    pivots, prev = [], 1
    for k in range(d):
        p = A[k][k]
        pivots.append(p)
        if p == 0 and k+1 < d:
            f = sp.Poly.from_list(g, t)
            z = sp.Dummy()
            b = sp.Poly(sp.cancel((f.as_expr()*f.diff().as_expr().subs(t,z)
                                  - f.as_expr().subs(t,z)*f.diff().as_expr())/(t-z)), t,z)
            M = sp.Matrix(d,d,lambda i,j: b.coeff_monomial(t**(d-1-i)*z**(d-1-j)))
            return [int(M[:i,:i].det()) for i in range(1,d+1)]
        for i in range(k+1, d):
            for j in range(i, d):
                num = p*A[i][j] - A[i][k]*A[k][j]
                A[j][i] = A[i][j] = num//prev
        prev = p
    return pivots

def sturm(g):
    P = sp.Poly.from_list(g[::-1], t)
    out = []
    for q, mult in P.sqf_list()[1]:
        seq = q.sturm()
        def variations(signs):
            s = [x for x in signs if x]
            return sum(a != b for a,b in zip(s,s[1:]))
        left = variations([sp.sign(h.LC())*(-1)**h.degree() for h in seq])
        right = variations([sp.sign(h.eval(0)) for h in seq])
        out.append((q.degree(), mult, left, right, left-right))
    return out

def candidate(r, m, g, ds):
    cert = sturm(g)
    print("nonpositive pivot:", r, m, "gamma ascending", g,
          "pivot signs", [int(sp.sign(x)) for x in ds], "sqf Sturm", cert, flush=True)
    if sum(mult*count for _,mult,_,_,count in cert) != len(g)-1:
        raise SystemExit("COUNTEREXAMPLE")

for r, g in gammas(1, R):
    if r == 7:
        assert g == [5040,147518,416724,85680]
    if r >= 8:
        ds = minors(g)
        if min(ds) <= 0:
            candidate(r, 1, g, ds)
        if r == 8:
            print("K9 gamma ascending", g, "sqf Sturm", sturm(g), flush=True)
print("complete-graph checks finished, ranks 8 through", R, flush=True)

# Every gamma coefficient has m-degree <= r-1: deg B_rj <= r-j,
# deg B_r0 <= r-1, and induction gives deg V_j <= j-1 for j>0.
# Hence the scaled k-minor has degree <= 2*k*(r-1). Recover it exactly
# in the integer-valued basis binom(m-3,h) using forward differences.
bounds = {(r,k): 2*k*(r-1) for r in range(3,R+1) for k in range(1,(r-1)//2+1)}
samples = {key: [] for key in bounds}
for h in range(max(bounds.values()) + 1):
    m = 3 + h
    for r,g in gammas(m, R):
        if r < 3 or h > bounds[r,len(g)-1]:
            continue
        ds = minors(g)
        if min(ds) <= 0:
            candidate(r, m, g, ds)
        for k,v in enumerate(ds, 1):
            if h <= bounds[r,k]:
                samples[r,k].append(v)

mixed = []
for key, row in samples.items():
    assert len(row) == bounds[key]+1 and row[0] > 0
    for h in range(len(row)):
        if row[0] < 0:
            mixed.append((key,h))
            break
        row = [b-a for a,b in zip(row,row[1:])]
print("scaled Hermite minors checked:", len(samples), "ranks 3..", R)
print("minors with a negative Newton coefficient (rank,k; first index):", mixed)
print("ranks certified for EVERY integer m>=3:",
      [r for r in range(3,R+1) if all(key[0]!=r for key,_ in mixed)])
```
