```python
from fractions import Fraction as F
from math import ceil, isqrt

import numpy as np
from scipy.optimize import linprog

# Resolve the ten inconclusive marked single-star controls from turn 3.
# The component certificate already covers all of these without a mark cap.
Q, E, K = 10**8, 102, 52
lo = {d: isqrt(Q*Q//d) for d in range(2, 106)}
x = {d: max(0, lo[2]-lo[d]-1) for d in lo}

def single(D, g, cap):
    ds = list(range(3, D+1))
    # lambda, excess price, degree-two-mark price, then three rebates
    # for the existence of a maximum-degree vertex, a maximum-direct-
    # degree vertex, and at least one marked vertex; then stub prices.
    n = 6+len(ds)
    rows, rhs, states, pairs = [], [], [], []
    for d in ds:
        for b in (0, 1):
            c = d-b
            X = lo[2]+1-lo[d]
            B = (c*X**2+b*(Q-lo[d])**2+Q-1)//Q
            for a in range(min(c,g)+1):
                z = F(a,2)-F(a,a+1)-b
                row = [0.0]*n
                row[:6] = [float(z), 2-c, -int(c==2),
                           int(d==D), int(a==g), b]
                row[6+d-3] = -a
                rows.append(row)
                rhs.append(-B/Q)
                states.append((c,b,d,a,z,B))
    for d in ds:
        for v in range(d,D+1):
            W = 2*x[d]*x[v]//Q
            row = [0.0]*n
            row[6+d-3] += 1
            row[6+v-3] += 1
            rows.append(row)
            rhs.append(W/Q)
            pairs.append((d,v,W))
    H = K+max(0,g-2)
    obj = [D-H,E,cap,-1,-1,-1]+[0]*len(ds)
    opt = linprog(obj, A_ub=rows, b_ub=rhs, method="highs",
                  bounds=[(0,1),(None,None)]+[(0,None)]*4+[(None,None)]*len(ds))
    assert opt.success, (D,g,cap,opt.message)
    L = max(0,min(Q,round(Q*opt.x[0])))
    h,i,j = (max(0,round(Q*v)) for v in opt.x[3:6])
    p = {d: round(Q*opt.x[6+d-3]) for d in ds}
    err = max([0]+[p[d]+p[v]-W for d,v,W in pairs])
    p = {d:w-(err+1)//2 for d,w in p.items()}
    assert all(p[d]+p[v] <= W for d,v,W in pairs)
    u,eta = None,F(0)
    for c,b,d,a,z,B in states:
        V = B+L*z-a*p[d]+(d==D)*h+(a==g)*i+b*j
        if c==2:
            eta = max(eta,V)
        else:
            u = V/(c-2) if u is None else max(u,V/(c-2))
    return ceil(E*u+cap*eta-h-i-j-(Q-L)*D-L*H)

for cap in (339,3):
    # 339 is unconditional for a violation. 3 uses the already certified
    # leafless rank-52 result and the supplied reduced-tail cost lemma.
    worst = {}
    positive = []
    for D in range(3,13):
        vals = [single(D,g,cap) for g in range(D+1)]
        worst[D] = max((v,g) for g,v in enumerate(vals))
        positive += [(D,g,v) for g,v in enumerate(vals) if v>0]
    print("single-star marked control, cap",cap,
          "worst (upper numerator / 1e8, g) by Delta:",worst)
    print("positive (Delta,g,numerator):",positive)

# Independent local form of the all-component certificate. Find whether
# coarse integer ticks suffice, without optimization, caps, or rebates.
# Charge each positive-excess vertex its fraction (c-2)/102 of the
# global threshold, using its own d <= Delta. Degree-two marks must pay
# for themselves. Check every possible local state and every stub pair.
for T in (1000,10000):
    root = {d:isqrt(T*T//d) for d in range(2,106)}
    y = {d:max(0,root[2]-root[d]-1) for d in root}
    p = {3:13*T//1000}
    p.update({d:min(2*y[3]*y[d]//T-p[3],(2*y[4]*y[d]-y[4]**2)//T)
              for d in range(4,106)})
    assert all(T*(p[d]+p[v])<=2*y[d]*y[v] for d in p for v in p)
    L = 52*T//100
    worst,free = None,None
    for c in range(2,105):
        for b in (0,1):
            if c==2 and b==0:
                continue
            d = c+b
            X = root[2]+1-root[d]
            B = (c*X**2+b*(T-root[d])**2+T-1)//T
            for a in range(c+1):
                w = F(a,a+1) if a<3 else 1+F((a-3)*(c-2),E)
                V = B-a*p[d]+L*(F(a,2)-w-b)
                if c==2:
                    item = (V,c,b,a)
                    free = item if free is None else max(free,item)
                else:
                    item = (E*V/(c-2)-(T-L)*d-L*K,c,b,a)
                    worst = item if worst is None else max(worst,item)
    print("component ticks",T,"max (signed ticks,c,b,a):",
          "positive-excess",worst,"zero-excess",free)
```
