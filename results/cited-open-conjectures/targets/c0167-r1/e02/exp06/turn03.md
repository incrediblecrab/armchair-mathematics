```python
import sympy as sp

k, h, z, b = sp.symbols("k h z b")

# Rational lower bound B on R, replacing each edge weight 1/sqrt(uv)
# by 2/(u+v). Try to close the remaining branches without finite exceptions.
for kind, t in (("edge", 1), ("clique", 2), ("star", 2)):
    groups = [(2, 1), (1, 2)] if kind == "star" else [(t, t+1)]
    p = t+1 if kind == "star" else 2*t
    S = sum(r*c for r,c in groups)
    C = h*sum(c*r*(r-1) for r,c in groups)/p
    counts = {k: 1, k-1: k-1-h*(t+1)}
    for r,c in groups:
        a = k-1+r
        counts[a] = counts.get(a, 0) + h*c

    # B = k + C + x, split into the bridge, the two spoke cliques
    # and the spoke-to-F adjacencies. The F-to-F weights already equal 1/p.
    x = 1/k-k
    classes = list(counts.items())
    for i,(a,c) in enumerate(classes):
        x += c*(c-1)/a
        for v,m in classes[:i]:
            x += 4*c*m/(a+v)
    x += sum(4*h*c*r/(k-1+r+p) for r,c in groups)
    x = sp.factor(x)
    print(kind, "B-k-C =", x if t==1 else sp.factor(x.subs(h,1)))

    H = b+1 if t==1 else 1
    K = 1+(t+1)*H+z
    shift = {k: K, h: H}
    N, D = (sp.Poly(v.subs(shift, simultaneous=True), b, z)
            for v in sp.fraction(x))
    if D.TC() < 0:
        N,D = -N,-D
    K = sp.Poly(K,b,z)
    pole = (K-p)*D+N
    P = (N*N+(K+1)*N*D+D*D)*pole - sp.Poly(2*H*S,b,z)*D**3
    for name, v in (("denom",D),("above pole",pole),("root test",P)):
        print(name, "constant", v.TC(), "min nonzero coeff", min(v.coeffs()),
              "negative coeffs", sum(c<0 for c in v.coeffs()))
    assert all(v.TC()>0 and min(v.coeffs())>0 for v in (D,pole,P))
```
