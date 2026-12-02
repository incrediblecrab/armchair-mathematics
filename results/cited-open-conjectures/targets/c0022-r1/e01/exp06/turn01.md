```python
import sympy as s

x, D, M, q, a = s.symbols("x D M q a")
one = s.Integer(1)

# Each row gives b_i=b(x_i), c_i=c(x_i), x_{i+1}=step(x_i).
# For Grassmann, D=[m]_q and M=[n-m]_q; for polar graphs D=[rank]_q.
# In a half-spin graph x_i=[2i]_q. Its intersection numbers count
# two-step paths in the hyperbolic parent, dividing by c_2=q+1.
half_b = (D-x)*(D-1-q*x)/(q+1)
half_c = x*(x-1)/(q*(q+1))
rows = [
    ("H(5,3)", (D-x)*(a-1), x, x+1, one, {D:5, a:3}),
    ("J(12,5)", (D-x)*(M-x), x**2, x+1, one, {D:5, M:7}),
    ("J_2(12,5)", q*(D-x)*(M-x), x**2, 1+q*x, 1/q, {D:31, M:127, q:2}),
    ("C_5(2)", q*(D-x), x, 1+q*x, 1/q, {D:31, q:2}),
    ("D_5(2)", D-x, x, 1+q*x, 1/q, {D:31, q:2}),
    ("half D_10(2)", half_b, half_c, 1+q+q**2*x, 1/q**2, {D:1023, q:2}),
    ("half D_11(2)", half_b, half_c, 1+q+q**2*x, 1/q**2, {D:2047, q:2}),
]

for name, b, c, step, rho, params in rows:
    # Difference of consecutive rows of (7), with h_i=rho^(i-1):
    # k-theta = b_{i-1}+c_i-c_{i-1}/rho-rho*b_i.
    gap = s.factor(b + c.subs(x, step) - c/rho - rho*b.subs(x, step))
    assert x not in gap.free_symbols
    print(name, "| symbolic k-theta =", gap)

    # Independent finite check: extract theta_1 from the radial spectrum
    # before computing any cosines or using the proposed rho.
    d = 5
    xs = [s.Integer(0)]
    for _ in range(d):
        xs.append(step.subs(params).subs(x, xs[-1]))
    B = [b.subs(params).subs(x,t) for t in xs]
    C = [c.subs(params).subs(x,t) for t in xs]
    k = B[0]
    A = [k-bi-ci for bi,ci in zip(B,C)]
    assert C[0] == B[-1] == 0
    L = s.diag(*A)
    for i in range(d):
        L[i,i+1], L[i+1,i] = B[i], C[i+1]
    roots = L.charpoly().as_poly().ground_roots()
    assert len(roots) == d+1
    top, theta = sorted(roots, reverse=True)[:2]
    assert top == k and k-theta == gap.subs(params)

    u = [one]
    for i in range(d):
        prev = C[i]*u[i-1] if i else 0
        u.append(((theta-A[i])*u[i]-prev)/B[i])
    assert (theta-A[d])*u[d] == C[d]*u[d-1]
    S = [(1-z)/(1-u[1]) for z in u]
    assert all(S[i]-S[i-1] == rho.subs(params)**(i-1) for i in range(1,d+1))
    R = [i*i/S[i] for i in range(1,d+1)]
    assert all(v < w for v,w in zip(R,R[1:]))
    print("  theta_1 =", theta, "| S_1,...,S_5 =", S[1:], "| R_3,R_4,R_5 =", R[2:])
```
