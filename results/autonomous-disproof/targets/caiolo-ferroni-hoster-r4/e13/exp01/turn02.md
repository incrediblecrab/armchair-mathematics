```python
from math import comb
from collections import Counter
import sympy as sp

t = sp.Symbol("t")
P = lambda a: sp.Poly(a, t, domain=sp.ZZ)
Z, I, T = P(0), P(1), P(t)
K = 31

# Normalized interval weights and Boolean augmented gamma polynomials (Prop. 4.6).
p, A = [I, I], [I]
for j in range(2, K+1):
    p.append(p[-1] - T*p[-2])
for j in range(1, K+1):
    A.append(sum(((-1)**(j-h+1)*comb(j,h)*p[j-h]*A[h]
                  for h in range(j)), Z))

def flag_B(k, s):
    m = 1 << (k-1)
    v = []
    for mask in range(m):
        z, h = 1, 0
        for j in range(1,k):
            if mask & (1 << (j-1)):
                z *= comb(s-h,j-h)
                h = j
        v.append(z)
    for j in range(k-1):
        for mask in range(m):
            if mask & (1 << j):
                v[mask] -= v[mask ^ (1 << j)]
    return P(sum(v[m-1-S]*t**S.bit_count() for S in range(m)
                 if not S & (S << 1)))

def roots_outward(q):
    rr = q.intervals(eps=sp.Rational(1, 2**64), fast=True)
    assert len(rr) == q.degree() and all(m == 1 and hi < 0
                                         for (lo,hi),m in rr)
    return [(-hi,-lo) for (lo,hi),m in reversed(rr)]

def separator(rows, d):
    nodes = []
    for j in range(1,d):
        a = max(row[j-1][1] for row in rows)
        b = min(row[j][0] for row in rows if len(row)>j)
        if a >= b:
            return None
        mid, lim = (a+b)/2, 1
        while not a < (v := mid.limit_denominator(lim)) < b:
            lim *= 2
        nodes.append(v)
    return nodes

def signed_minima(Q, nodes, d):
    return [min((-1)**j*v.q**d*q.eval(-v) for q in Q)
            for j,v in enumerate([sp.Integer(0)]+nodes)]

F, N = [I], [I]
tot = 0
for k in range(2,K+1):
    # Independent stable-descent enumerator, refined by first letter.
    suffix, prefix = sum(F,Z), Z
    FF, NN = [], []
    for f in range(k):
        NN.append(suffix)
        FF.append(suffix + T*prefix)
        if f < k-1:
            suffix -= F[f]
            prefix += N[f]
    F, N = FF, NN
    if k < 7:
        continue
    b = [(-1)**(k-j+1)*p[k-j]*A[j] for j in range(k)]
    if k in (7,8):
        for s in (k,k+1,k+4):
            assert flag_B(k,s) == sum((comb(s,j)*b[j] for j in range(k)),Z)
    Q = [sum(((k-j)*comb(k+1,j-i)*b[j] for j in range(i,k)),Z)
         for i in range(k)]
    for i,q in enumerate(Q):
        assert q == sum(((l+1)*comb(k-1-l,i)*F[l] for l in range(k-i)),Z)
    d = k//2
    assert all(q.degree() in (d-1,d) and q.LC()>0 for q in Q)
    # First try isolating just the two endpoint polynomials. Exact signs
    # then isolate roots for every intermediate polynomial by degree.
    nodes = separator([roots_outward(Q[0]), roots_outward(Q[-1])],d)
    if nodes is None or min(signed_minima(Q,nodes,d)) <= 0:
        nodes = separator([roots_outward(q) for q in Q],d)
    if nodes is None:
        print("No certified strict common gap at rank",k+1,flush=True)
        continue
    mins = signed_minima(Q,nodes,d)
    assert min(mins)>0
    tot += k
    print("rank",k+1,"degrees",dict(Counter(q.degree() for q in Q)),
          "strict common nodes",len(nodes),flush=True)
    if k in (7,8):
        print("  nodes from zero:",[-v for v in nodes],
              "signed minima from zero:",mins,
              "minimum full-degree leading coefficient:",
              min(q.LC() for q in Q if q.degree()==d),flush=True)
print("Total certified:",tot,flush=True)
```
