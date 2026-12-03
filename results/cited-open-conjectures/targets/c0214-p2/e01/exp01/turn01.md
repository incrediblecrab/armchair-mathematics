```python
from math import comb, factorial
from fractions import Fraction
import sympy as sp

def hook_test(lam, mu):
    mu = tuple(mu) + (0,) * (len(lam) - len(mu))
    n = sum(lam) - sum(mu)
    states = []
    def visit(s):
        i = len(s)
        if i == len(lam):
            states.append(s)
            return
        hi = min(lam[i], max(0, s[-1] - 1)) if i else lam[i]
        for z in range(mu[i], hi + 1):
            visit(s + (z,))
    visit(())
    idx = {s:i for i,s in enumerate(states)}
    edges = [[] for _ in lam]
    for u,s in enumerate(states):
        for i in range(len(s)):
            w = idx.get(s[:i] + (s[i]+1,) + s[i+1:])
            if w is not None:
                edges[i].append((u,w))

    # D marks ideals containing the northeast cell. E = ZD - DZ,
    # so F(0,p) = B(p)-B(p-1), B(p) = (Z^p D Z^(-p))[bottom,top].
    marked = [i for i,s in enumerate(states) if s[0] == lam[0]]
    f = [0]*len(states)
    g = f.copy()
    f[idx[mu]] = g[idx[tuple(lam)]] = 1
    prev = 0
    values = []
    for p in range(1,n+2):
        for row in edges:
            for u,w in row:
                f[w] += f[u]
                g[u] -= g[w]
        b = sum(f[i]*g[i] for i in marked)
        values.append(b-prev)
        prev = b
    power = []
    while values:
        j = len(power)
        power.append((-1)**j * values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    assert power.pop() == 0
    while power and not power[-1]:
        power.pop()
    if not power:
        return len(states), [], []
    d = len(power)-1
    # A(x) = sum_k H[k] x^k (1-x)^(d-k).
    H = [sum(comb(d-j,k-j)*power[j] for j in range(k+1)) for k in range(d+1)]
    return len(states), power, H

def inspect(name, lam, mu):
    m, power, H = hook_test(lam,mu)
    print(name, "cells",sum(lam)-sum(mu),"ideals",m, end="; ")
    if not H:
        print("A identically zero", flush=True)
        return
    d = len(H)-1
    lo = next(i for i,a in enumerate(H) if a)
    hi = max(i for i,a in enumerate(H) if a)
    core = H[lo:hi+1]
    L22 = Fraction(sum(a*factorial(2+k)*factorial(2+d-k) for k,a in enumerate(H)), factorial(d+5))
    print("degree", d, "endpoint orders",(lo,d-hi),"H signs (+,0,-)",
          (sum(a>0 for a in core),core.count(0),sum(a<0 for a in core)),
          "linear(2,2)", L22, flush=True)
    if name in ("r=2","r=3","stair=4"):
        print("  H from first through last nonzero:", core, flush=True)
    if min(core) < 0:
        y = sp.Symbol("y")
        Q = sp.Poly.from_list(core[::-1], y)
        print("  positive-root isolation in y=x/(1-x):",
              Q.intervals(inf=0, eps=sp.Rational(1,10000)), flush=True)
        for den in range(2,151):
            for num in range(1,den):
                s = sum(a*num**k*(den-num)**(d-k) for k,a in enumerate(H))
                if s < 0:
                    print("  A negative at",Fraction(num,den),flush=True)
                    v,h = 2*num,2*(den-num)
                    for _ in range(40):
                        # Divide the beta integral by Beta(v+1,h+1), preserving its sign.
                        z = Fraction(sum(a * sp.rf(v+1,k) * sp.rf(h+1,d-k)
                                         for k,a in enumerate(H)), int(sp.rf(v+h+2,d)))
                        if z < 0:
                            print("  WITNESS v,h",v,h,"linear/Beta(v+1,h+1)",z,flush=True)
                            return
                        v,h = 2*v,2*h
                    return

for r in range(2,9):
    inspect(f"r={r}", (4*r,3*r,2*r,r), (2*r,))
for k in range(4,10):
    inspect(f"stair={k}", tuple(range(k,0,-1)), ())
```
