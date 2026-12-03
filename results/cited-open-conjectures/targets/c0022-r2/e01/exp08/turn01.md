```python
import sympy as s

# D=q^d, M=q^(n-d) for Grassmann or q^e for bilinear, T=q^i.
q, D, M, T = s.symbols("q D M T", positive=True)
G = (D/T - 1 - (D-1)**2/(D*M-1))/(q-1)
B = (D*M/T - D - M + 1)/(q-1)
families = [
    ("Grassmann", q*(D-T)*(M-T)/(q-1)**2, (T-1)**2/(q-1)**2,
     G, q*(D-1)*(M-1)/(q-1)**2 - (D*M-1)/(q-1), [(2,5,5), (4,5,7)]),
    ("Bilinear", (D-T)*(M-T)/(q-1), T*(T-1)/(q*(q-1)),
     B, B.subs(T,q), [(2,5,6), (4,5,7), (2,1,1)]),
]

for name, b, c, f, theta, cases in families:
    k = b.subs(T,1)
    u = s.factor(f/f.subs(T,1))
    S = s.factor((1-u)/(1-u.subs(T,q)))
    residual = s.factor(c*u.subs(T,T/q) + (k-b-c-theta)*u + b*u.subs(T,q*T))
    assert residual == 0 and s.cancel(u.subs(T,1)-1) == 0
    assert s.cancel(k*u.subs(T,q)-theta) == 0
    assert s.cancel(S-q*(T-1)/(T*(q-1))) == 0
    assert s.cancel(S.subs(T,q*T)-S-1/T) == 0

    # On first differences h_i=u_{i-1}-u_i the radial matrix has
    # off-diagonals c_{i-1}, b_i. Certify its positive eigenvector h_i=q^(1-i).
    diff_residual = s.factor(q*c.subs(T,T/q) + k-b.subs(T,T/q)-c + b/q-theta)
    assert diff_residual == 0
    print(name, "radial and positive-difference residuals:", residual, diff_residual,
          "S_i:", S, "S_(i+1)-S_i:", s.factor(S.subs(T,q*T)-S))

    for Q, d, m in cases:
        sub = {q:Q, D:Q**d, M:Q**m}
        bs = [b.subs(sub).subs(T,Q**i) for i in range(d+1)]
        cs = [c.subs(sub).subs(T,Q**i) for i in range(d+1)]
        L = s.zeros(d+1)
        for i in range(d+1):
            L[i,i] = bs[0]-bs[i]-cs[i]
            if i: L[i,i-1] = cs[i]
            if i<d: L[i,i+1] = bs[i]
        roots = sorted(s.polys.polytools.ground_roots(L.charpoly().as_poly()), reverse=True)
        assert len(roots) == d+1 and roots[1] == theta.subs(sub)
        U = [s.Integer(1)]
        for i in range(d):
            U.append(((roots[1]-L[i,i])*U[i] - (cs[i]*U[i-1] if i else 0))/bs[i])
        R = [s.factor(i*i*(1-U[1])/(1-U[i])) for i in range(1,d+1)]
        assert all(x < y for x,y in zip(R,R[1:]))
        print("  (q,d,m) =", (Q,d,m), "k,theta1 =", roots[:2], "i^2/S_i =", R)
```
