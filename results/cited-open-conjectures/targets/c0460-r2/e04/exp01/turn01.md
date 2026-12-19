```python
from fractions import Fraction as F
from math import ceil, isqrt

import numpy as np
from scipy.optimize import linprog

K, E, Q = 52, 102, 10**8  # E = sum(core_degree - 2)
lo = {d: isqrt(Q*Q // d) for d in range(2, 106)}
xl = {d: max(0, lo[2] - lo[d] - 1) for d in lo}
xh = {d: lo[2] + 1 - lo[d] for d in lo}

def base(c, b):
    # Upper bound, in ticks of 1/Q, on this endpoint's contribution
    # before subtracting the penalties for direct edges. A length-one
    # tail has at least as much defect as a length-two tail.
    d = c + b
    return (c*xh[d]**2 + b*(Q-lo[d])**2 + Q-1) // Q

assert 4*base(2, 1) < Q
# Unconditional budget for marked core-degree-two vertices in a violation:
# t2 <= t < S <= (5/2)*102 + t2/4, since the base for c>=3 is
# <= c/2+1 <= (5/2)(c-2). Thus t2 <= 339; no assumption on R(core).
CAP = 339

def weight(c, a, component):
    if not component or a < 3:
        return F(a, a+1)
    # In a component of size s and maximum direct degree g>=3, a
    # spanning tree containing a g-star misses >=g-2 vertices on any
    # path. Its minimum-diameter spanning tree does at least as well.
    # Hence f_C + misses_C >= s+g-3. Distribute the bonus using
    # sum_C(c-2) <= 102. For g<=2 use the direct forest bound alone.
    return 1 + F((a-3)*(c-2), E)

def screen(D, marked, component, cap=CAP):
    types = [(c, b) for b in range(1+int(marked))
             for c in range(2 if b else 3, min(104, D-b)+1)]
    ds = sorted({c+b for c, b in types})
    ix = {d: i+5 for i, d in enumerate(ds)}
    N = 5+len(ds)
    # Variables: lambda, excess-budget price u, mandatory-max rebate h,
    # mandatory-mark rebate j, degree-two-mark price eta, stub prices p_d.
    rows, rhs, local, pairs = [], [], [], []
    for c, b in types:
        d = c+b
        aa = {0, c}
        if component:
            aa.update(range(1, min(3, c)+1))
        # The omitted a are covered by concavity of a/(a+1) in the
        # first pass, and by affinity above a=3 in the component pass.
        for a in sorted(aa):
            w = weight(c, a, component)
            z = F(a, 2)-w-b
            row = np.zeros(N)
            row[:5] = [float(z), 2-c, int(d == D), b, -int(c == 2)]
            row[ix[d]] = -a
            B = base(c, b)
            rows.append(row)
            rhs.append(-B/Q)
            local.append((c, b, d, a, z, B))
    for i, d in enumerate(ds):
        for v in ds[i:]:
            W = 2*xl[d]*xl[v] // Q
            row = np.zeros(N)
            row[ix[d]] += 1
            row[ix[v]] += 1
            rows.append(row)
            rhs.append(W/Q)
            pairs.append((d, v, W))
    obj = np.zeros(N)
    obj[:5] = [D-K, E, -1, -1, cap]
    bounds = [(0, 1), (None, None), (0, None),
              (0, None if marked else 0), (0, None if marked else 0)]
    opt = linprog(obj, A_ub=np.asarray(rows), b_ub=rhs,
                  bounds=bounds+[(None, None)]*len(ds), method="highs")
    if not opt.success:
        raise RuntimeError((D, marked, opt.message))

    # From here on the certificate is entirely rational. The optimizer
    # proposes prices; neither its objective nor its feasibility is trusted.
    L = max(0, min(Q, round(Q*opt.x[0])))
    h = max(0, round(Q*opt.x[2]))
    j = max(0, round(Q*opt.x[3])) if marked else 0
    p = {d: round(Q*opt.x[ix[d]]) for d in ds}
    error = max([0]+[p[d]+p[v]-W for d, v, W in pairs])
    p = {d: x-(error+1)//2 for d, x in p.items()}
    assert all(p[d]+p[v] <= W for d, v, W in pairs)
    u, eta = None, F(0)
    for c, b, d, a, z, B in local:
        V = B+L*z-a*p[d]+(d == D)*h+b*j
        if c == 2:
            eta = max(eta, V)
        else:
            price = V/(c-2)
            u = price if u is None else max(u, price)
    # S minus the lambda-mixture of the Delta and protected-tree bounds.
    ub = ceil(E*u + cap*eta - h - j - (Q-L)*D - L*K)
    return ub, (L, h, j, u, eta, tuple(p.values()))

print("All upper bounds are integer numerators over", Q, flush=True)
for D in (8, 9, 10):
    raw, _ = screen(D, False, False)
    comp, cert = screen(D, False, True)
    print("leafless Delta, forest-only, component:", D, raw, comp,
          "component prices:", cert, flush=True)

vals, conditional = {}, {}
for D in range(3, 106):
    ub, _ = screen(D, True, True)
    vals[D] = ub
    if ub > 0:
        # Separately identified: using this sharper mark cap requires
        # that the leafless rank-52 core already satisfies the inequality.
        conditional[D] = screen(D, True, True, cap=3)[0]
worst = max(vals, key=vals.get)
print("marked unrestricted Delta=3..105; excluded:",
      sum(x <= 0 for x in vals.values()), "/", len(vals))
print("largest marked bound (Delta, numerator):", worst, vals[worst])
print("positive marked budgets (Delta, unconditional, core-conditional):",
      [(d, vals[d], conditional[d]) for d in conditional])
```
