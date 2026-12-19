```python
from fractions import Fraction
from itertools import product
from math import comb, factorial

params = list(product((7, 8, 9), (5, 6), (2, 3, 4)))
mu = (9, 6, 4, 2, 0, 0)
outer = {p: (14, 12, 10, *p) for p in params}
largest = outer[9, 6, 4]
x, leaf = (5, 6), (5, 5)

def diagram(lam):
    return {(i, j) for i, (l, m) in enumerate(zip(lam, mu), 1)
            for j in range(i + m, i + l)}

P = diagram(largest)
D = len(P)
assert {v for v in P if sum(abs(a-b) for a,b in zip(v, leaf)) == 1} == {x}

# All 18 deleted shapes are ideals of the largest deleted shape.
cells = sorted(P - {leaf})
bit = {v: 1 << k for k, v in enumerate(cells)}
masks = [0]
for i, j in cells:
    pred = bit.get((i-1, j), 0) | bit.get((i, j-1), 0)
    masks += [m | bit[i, j] for m in masks if m & pred == pred]
idx = {m: k for k, m in enumerate(masks)}
end = {p: idx[sum(bit[v] for v in diagram(lam) - {leaf})]
       for p, lam in outer.items()}
edges = []
for v in cells:
    b = bit[v]
    edges.append([(idx[m ^ b], k) for k, m in enumerate(masks)
                  if m & b and m ^ b in idx])

N = [0] * len(masks)
N[idx[0]] = 1
W = [0] * len(masks)
omits_x = [k for k, m in enumerate(masks) if not m & bit[x]]
unweighted = {p: [0] for p in params}
weighted = {p: [0] for p in params}
for t in range(1, D + 2):
    for k in omits_x:
        W[k] += N[k]
    # Every inclusion has exactly one insertion order respecting this sweep.
    for layer in edges:
        for i, j in layer:
            N[j] += N[i]
            W[j] += W[i]
    for p, k in end.items():
        unweighted[p].append(N[k])
        weighted[p].append(W[k])

def reconstruct(values, d):
    row = values[:d+1]
    delta = []
    while row:
        delta.append(row[0])
        row = [v-u for u, v in zip(row, row[1:])]
    den = factorial(d)
    poly = [0] * (d+1)
    falling = [1]
    for k, n in enumerate(delta):
        scale = n * (den // factorial(k))
        for i, v in enumerate(falling):
            poly[i] += scale * v
        falling = [a-k*b for a,b in zip([0]+falling, falling+[0])]
    for t, val in enumerate(values):
        assert sum(v*t**k for k, v in enumerate(poly)) == den * val
    assert poly[0] == 0 and poly[-1] > 0
    return [Fraction(v, den) for v in poly], delta

# Independent strict-chain counts on the original shape: intervals of
# strict partitions, with no deleted cell, distinguished cell, or weights.
states = [s for s in product(*(range(m, l+1) for m,l in zip(mu, largest)))
          if all(a>b or b==0 for a,b in zip(s,s[1:]))]
sid = {s: k for k,s in enumerate(states)}
row_edges = []
for r in range(6):
    layer = []
    for k,s in enumerate(states):  # lex order: shorter row r comes first
        prev = s[:r] + (s[r]-1,) + s[r+1:]
        if prev in sid:
            layer.append((sid[prev], k))
    row_edges.append(layer)
f = [0] * len(states)
f[sid[mu]] = 1
chains = {p: [0] for p in params}
for j in range(1, D+2):
    g = f.copy()
    for layer in row_edges:
        for h,k in layer:
            g[k] += g[h]
    f = [v-u for u,v in zip(f,g)]  # proper inclusions only
    for p,lam in outer.items():
        chains[p].append(f[sid[lam]])

metrics = {}
npos = nzero = nneg = 0
print("c b a | degree | [t]Omega | [t]Omega_T | [t]E | -[t]E/[t]Omega_T")
for p in params:
    d = sum(outer[p])-sum(mu)
    w, delta = reconstruct(weighted[p], d)
    u, _ = reconstruct(unweighted[p], d-1)
    C = chains[p]
    assert C[:d+1] == delta and not any(C[d+1:])
    assert w[1] == sum(Fraction((-1)**(j-1)*C[j],j) for j in range(1,d+1))
    e = 2*w[1] - u[1]
    ratio = -e/u[1]
    metrics[p] = (w[1], u[1], e, ratio)
    print(*p, "|", d, "|", w[1], "|", u[1], "|", e, "|", ratio)
    npos += sum(v>0 for v in w[1:])
    nzero += sum(v==0 for v in w[1:])
    nneg += sum(v<0 for v in w[1:])
    if any(v<0 for v in w):
        print("COUNTEREXAMPLE:", outer[p], mu, "negative coefficients",
              [(k,str(v)) for k,v in enumerate(w) if v<0],
              "proper-chain counts C_1,...,C_d:", C[1:d+1])
print("Target nonconstant coefficients (+,0,-):", npos, nzero, nneg)
print("Centered linear coefficients (<0,=0,>0):",
      [sum((v[2]>0)-(v[2]<0)==s for v in metrics.values()) for s in (-1,0,1)])
for k, name in enumerate(("target linear","unweighted linear","centered linear","cancellation ratio")):
    lo, hi = min(v[k] for v in metrics.values()), max(v[k] for v in metrics.values())
    print(name, "min", lo, [p for p,v in metrics.items() if v[k]==lo],
          "max", hi, [p for p,v in metrics.items() if v[k]==hi])
for r in range(3):
    pairs = [(p,q) for p in params
             if (q := p[:r]+(p[r]+1,)+p[r+1:]) in metrics]
    print("Increase", "cba"[r], "(down,equal,up) for target linear and cancellation ratio:",
          [[sum(((metrics[q][k]>metrics[p][k])-(metrics[q][k]<metrics[p][k]))==s
                for p,q in pairs) for s in (-1,0,1)] for k in (0,3)])
```
