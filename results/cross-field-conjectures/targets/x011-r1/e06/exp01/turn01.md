```python
from fractions import Fraction as Q
from itertools import product

cases = [
    (4, Q(1), Q(1, 6), Q(5, 2), Q(1, 3)),
    (6, Q(5, 6), Q(11, 120), Q(15, 4), Q(5, 27)),
]
total = 0

for n, d, g, B, U in cases:
    m = n - 1
    signs = list(product((-1, 1), repeat=n))
    N = len(signs)
    beta = Q(sum(abs(sum(s)) for s in signs), N)
    weights = [Q(1, abs(sum(s[:m]))) for s in signs]
    assert sum(1 / w for w in weights) / N == beta
    gram = [[sum(w*s[i]*s[j] for s, w in zip(signs, weights)) / N
             for j in range(n)] for i in range(n)]
    for i, j in product(range(n), repeat=2):
        expected = d-g if i == j else -g if max(i, j) < m else 0
        assert gram[i][j] == expected
    print(f"n={n}: beta={beta}, Gram diagonal={gram[0][0]}, "
          f"first-block off-diagonal={gram[0][1]}, cross-block={gram[0][-1]}")

    # The ordered cube is a simplex. Only its all-ones vertex is cut off.
    simplex = [tuple(Q(i < j) for i in range(n)) for j in range(n+1)]
    vertices = {f"step{j}": a for j, a in enumerate(simplex) if sum(a) <= m}
    for j in range(m):
        a = simplex[j]
        t = Q(m - sum(a), n - sum(a))
        vertices[f"cut{j}"] = tuple(x + t*(1-x) for x in a)
    assert len(set(vertices.values())) == 2*n-1

    def PD(a):
        W, v = sum(x*x for x in a), a[-1]
        return (d*W - g*(sum(a[:-1])**2 + v*v),
                d*(n-W) - g*(1-v*v))

    for u in (Q(0), U):
        # Eigenvalues of half the Hessian: transverse to 1_m,
        # parallel to 1_m, and along the isolated last coordinate.
        eigs = (d*(1-u), d*(1-u)-m*g, (d-g)*(1-u))
        assert min(eigs) >= 0
        values = {k: p+u*D for k, a in vertices.items() for p, D in [PD(a)]}
        mx = max(values.values())
        slack = beta*(1+u) - mx
        assert slack >= 0
        total += len(values)
        print(f"  u={u}: {len(values)} vertices, max(P+uD)={mx}, "
              f"at {','.join(k for k in values if values[k] == mx)}, "
              f"slack={slack}, min half-Hessian eigenvalue={min(eigs)}")

    # W>=B: P<=beta by the u=0 check, D<=d(n-B).
    # W<=B: Jensen increases with W for u<=1; at W=B it
    # decreases with u because 2B>=n.
    assert 0 < U < 1 and 2*B >= n and 0 <= g < d
    jensen_U = (B + U*(n-B))/(1+U)
    assert d*(n-B) <= beta and jensen_U <= beta**2
    print(f"  large-u split: d(n-B)={d*(n-B)}, Jensen at (B,U)={jensen_U}")

    # Check the arithmetic linking this interior certificate to the
    # logged endpoint shell. Both h inequalities reduce to affine ones.
    u0, alpha = n/beta**2-1, beta/m
    for h in (Q(0), Q(1)):
        assert alpha*(2-h)+(1-alpha)*h <= 2-h  # 2hL <= 1
        assert alpha*(2-h)+(1-alpha)*h <= 1    # h(2-h)L <= 1/2
    c = Q(1, 2) + Q(m, 2*n)*max(0, 1-alpha/u0)
    shell_slack = beta**2 - 2*beta*c - u0*c*c
    assert beta > c > 0 and shell_slack > 0
    beta_next = Q(sum(abs(sum(s)) for s in product((-1, 1), repeat=n+1)), 2*N)
    assert beta_next == Q(n+1, n)*beta
    score = Q(1, 2) + beta/(2*n)
    print(f"  shell c={c}, squared-comparison slack={shell_slack}; "
          f"deletion beta[{n+1}]={beta_next}; score cap for both sizes={score}")

assert total == 36
print("Exact vertex evaluations:", total)
```
