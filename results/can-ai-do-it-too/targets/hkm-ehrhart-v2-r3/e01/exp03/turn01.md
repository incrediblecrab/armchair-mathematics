```python
from functools import cache
from math import comb
import sympy as sp

pairs = sorted(
    [(a, b) for b in (6, 10, 14) for a in (2*b, 4*b, 6*b, 6*b+1)],
    key=lambda ab: (sum(ab), ab[1])
)
needed = {k for pair in pairs for k in pair}
S = max((a+b-1)//2 + 1 for a, b in pairs)

# Adjoin a signed coordinate t, leaving norm budget s-|t|.
C = {}
prev = [{0: 1} for s in range(S+1)]
for k in range(1, max(needed)+1):
    cur = [
        {j: sum(prev[s-abs(t)].get(j-t, 0) for t in range(-s, s+1))
         for j in range(-s, s+1)}
        for s in range(S+1)
    ]
    if k in needed:
        C[k] = cur
    prev = cur

@cache
def slice_count(k, p, q):
    return sum((-1)**i * comb(k-1, i) * comb(k-1+p-i, k-1)
               * comb(k-1+q-i, k-1) for i in range(min(k-1, p, q)+1))

for k, rows in C.items():
    for s, row in enumerate(rows):
        for j, count in row.items():
            assert count == slice_count(k, (s+j)//2, (s-j)//2)

x = sp.symbols("x")
X = sp.Poly(x, x, domain=sp.QQ)

def squared_polynomial(a, b):
    d = a+b-1
    m, e = divmod(d, 2)
    h = [sum(v*C[b][s][-j] for j, v in C[a][s].items())
         for s in range(m+2)]
    assert h[:2] == [1, 2*a*b+1]
    nodes = [(2*s+1)**2 for s in range(m+1)]
    row = [sp.Rational(h[s], (2*s+1)**e) for s in range(m+1)]
    coeff = []
    for order in range(1, m+2):
        coeff.append(row[0])
        row = [(row[i+1]-row[i])/(nodes[i+order]-nodes[i])
               for i in range(len(row)-1)]
    q = sp.Poly(0, x, domain=sp.QQ)
    for node, c in reversed(list(zip(nodes, coeff))):
        q = q*(X-node) + c
    assert q.degree() == m
    # Includes one independently counted dilation not used for interpolation.
    assert all((2*s+1)**e * q.eval((2*s+1)**2) == v for s, v in enumerate(h))
    return q.clear_denoms(convert=True)[1].primitive()[1]

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm_endpoints(f):
    chain = [f]
    if f.degree() > 0:
        chain.append(f.diff().primitive()[1])
    while chain[-1].degree() > 0:
        g = chain[-1]
        # Positive divisor LC makes prem a positive multiple of ordinary rem.
        r = -chain[-2].prem(g if g.LC() > 0 else -g)
        assert not r.is_zero, "factor was not square-free"
        chain.append(r.primitive()[1])
    return (variations([(-1)**p.degree()*p.LC() for p in chain]),
            variations([p.TC() for p in chain]),
            variations([p.LC() for p in chain]))

print("a b degQ | factors: (degree,multiplicity,V-inf,V0,V+inf,zero) "
      "| weighted: (negative,zero,positive,nonreal)", flush=True)
for a, b in pairs:
    q = squared_polynomial(a, b)
    factors = []
    neg = zero = pos = 0
    for f, mult in q.sqf_list()[1]:
        degree = f.degree()
        z = int(f.TC() == 0)
        if z:
            f = f.exquo(sp.Poly(x, x, domain=sp.ZZ))
        left, mid, right = sturm_endpoints(f)
        factors.append((degree, mult, left, mid, right, z))
        neg += mult*(left-mid)
        zero += mult*z
        pos += mult*(mid-right)
    nonreal = q.degree()-neg-zero-pos
    assert nonreal >= 0 and nonreal % 2 == 0
    print(a, b, q.degree(), "|", factors, "|", (neg, zero, pos, nonreal),
          "COUNTEREXAMPLE" if pos or nonreal else "all on R", flush=True)
```
