```python
from itertools import combinations
from math import comb
import sympy as sp

t = sp.symbols("t", integer=True, positive=True)
a, b = sp.symbols("a b", nonnegative=True)
C = [tuple(sorted((i, (i+1) % 9))) for i in range(9)]
K = list(combinations(range(9), 2))

for name, edges in [("anti-C9", C), ("KG(9,2)", K)]:
    v = len(edges)
    U = sp.Matrix([[int(j in e) for j in range(9)] for e in edges])
    H = U*U.T - sp.eye(v)
    r = sum(H.row(0))
    assert H*sp.ones(v,1) == r*sp.ones(v,1)

    # PSD witness UU^T/2: squared error (h-p)/4, where
    # h=w^T H w and p=sum(w_i^2). The slack times 16 is 8h+4p-3n^2.
    # For w=a*1+b*1_S, certify every coefficient for every S.
    const = 8*v*r + 4*v - 3*v*v
    mixed_per_cell = 16*r + 8 - 6*v
    bb = []
    for k in range(v+1):
        # If d_j counts selected pairs through point j, h(1_S)=sum(d_j^2)-k.
        # Integers of sum 2k minimize sum of squares when nearly equal.
        q, rem = divmod(2*k, 9)
        hmin = (9-rem)*q*q + rem*(q+1)**2 - k
        bb.append(8*hmin + 4*k - 3*k*k)
    assert min(const, mixed_per_cell, *bb) >= 0
    print(name, "two-level subsets certified", sum(comb(v,k) for k in range(v+1)),
          "slack*16 coefficients: a^2 =", const, "ab =", mixed_per_cell, "* |S|",
          "b^2 lower bounds by |S| =", bb)

    # A full-support, non-4-colorable family with two rare conflicting cells.
    anchors = [edges.index(C[j]) for j in [0,3,5,7]]
    small = [edges.index(C[j]) for j in [1,2]]
    w = sp.ones(v,1)
    L, z = t**3, t**2
    for i, wi in zip(anchors + small, [L,L,L+z,L+z,z,z]):
        w[i] = wi
    n = sp.expand(sum(w))
    h = sp.expand((w.T*H*w)[0])
    D = sp.expand(h - n**2/4)
    T = sp.expand(n**2-h)
    Q = H[:, anchors]
    u = sp.Matrix([int(i in small) for i in range(v)])
    G = Q*Q.T + u*u.T/2
    R = H-G
    hi = sp.expand((w.T*R.multiply_elementwise(R)*w)[0])

    # The reversal-odd subspace of the four-cell principal path has
    # 2x2 matrix [[L,sqrt(L*z)],[sqrt(L*z),0]]. Interlacing and
    # sqrt(1+4z/L) <= 1+2z/L give a rational lower bound on s^-(H_w).
    lo = (L*z/(L+z))**2
    slack = sp.expand(3*D/4-hi)
    dense = sp.expand(16*T-9*n**2)
    for start in range(1,100):
        if all(all(c >= 0 for c in sp.Poly(p.subs(t,t+start),t).all_coeffs())
               and p.subs(t,start)>0 for p in (slack,dense,D)):
            break
    else:
        raise AssertionError("no positive-coefficient certificate")
    print("full family: n =", n, "D =", D, "s^- upper =", hi,
          "density and complement bound certified for all t >=", start)
    print("s^-/D limits, lower and upper:",
          sp.limit(lo/D,t,sp.oo), sp.limit(hi/D,t,sp.oo))
    T0 = 1024
    print("t =", T0, "s^-/D in", tuple(sp.factor(z0.subs(t,T0)) for z0 in (lo/D,hi/D)),
          flush=True)
```
