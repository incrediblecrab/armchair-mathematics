```python
from fractions import Fraction
from math import lcm
import sympy as sp

S = 64
u = sp.Symbol("u")
U = sp.Poly(u, u, domain=sp.ZZ)

# B[j][s][s+h] counts all j-vectors with sum h and norm at most s.
B = [[[0]*s + [1] + [0]*s for s in range(S+1)]]
for j in range(1, 34):
    layer = []
    for s in range(S+1):
        row = [0]*(2*s+1)
        for v in range(-s, s+1):
            r = s-abs(v)
            offset = s+v-r
            for i, count in enumerate(B[-1][r]):
                row[offset+i] += count
        assert row == row[::-1]
        layer.append(row)
    B.append(layer)

def reconstruct(a, b):
    d = a+b-1
    m, e = divmod(d, 2)
    H = [sum(x*y for x, y in zip(B[a][s], reversed(B[b][s])))
         for s in range(d+1)]
    assert H[:2] == [1, 1+2*a*b]
    nodes = [(2*s+1)**2 for s in range(m+1)]
    col = [Fraction(H[s], (2*s+1)**e) for s in range(m+1)]
    newton = [col[0]]
    for k in range(1, m+1):
        col = [(v-w)/(nodes[i+k]-nodes[i])
               for i, (w, v) in enumerate(zip(col, col[1:]))]
        newton.append(col[0])
    c = [newton[-1]]  # ascending power coefficients
    for i in reversed(range(m)):
        c = ([newton[i]-nodes[i]*c[0]]
             + [v-nodes[i]*w for v, w in zip(c, c[1:])]
             + [c[-1]])
    den = lcm(*(v.denominator for v in c))
    ints = [int(v*den) for v in reversed(c)]
    # Check against all d+1 lattice counts, including the unused samples.
    for s, h in enumerate(H):
        t = 2*s+1
        val = 0
        for z in ints:
            val = val*t*t+z
        assert t**e*val == den*h
    P = sp.Poly.from_list(ints, u, domain=sp.ZZ).primitive()[1]
    assert P.degree() == m and P.LC() > 0
    return P, H[:m+1]

def variations(vals):
    signs = [1 if v > 0 else -1 for v in vals if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm_endpoints(p):
    seq = [p]
    q = p.diff()
    while not q.is_zero:
        seq.append(q)
        # Positive-leading divisor makes prem a positive multiple of rem.
        divisor = q if q.LC() > 0 else -q
        r = (-p.prem(divisor)).primitive()[1]
        p, q = q, r
    assert seq[-1].degree() == 0
    return (variations([(-1)**f.degree()*f.LC() for f in seq]),
            variations([f.TC() for f in seq]),
            variations([f.LC() for f in seq]))

def certify(P):
    neg = zero = pos = 0
    details = []
    for f, mult in P.sqf_list()[1]:
        has_zero = f.TC() == 0
        if has_zero:
            zero += mult
            f = f.exquo(U)
        left, mid, right = sturm_endpoints(f)
        neg += mult*(left-mid)
        pos += mult*(mid-right)
        details.append((f.degree(), mult, bool(has_zero), left, mid, right))
    return (neg, zero, pos, P.degree()-neg-zero-pos), details

first_bad = None
passed = 0
print("n | K(n,n), K(n+1,n): Q-root counts (negative,zero,positive,nonreal), with multiplicity", flush=True)
for n in range(6, 33):
    rows = []
    for a in (n, n+1):
        P, samples = reconstruct(a, n)
        counts, details = certify(P)
        rows.append(counts)
        if counts[2] or counts[3]:
            if first_bad is None:
                first_bad = (a, n, samples, P.all_coeffs(), details)
        else:
            passed += 1
        if (a, n) in {(6, 6), (32, 32), (33, 32)}:
            print("endpoint certificate", (a, n),
                  "(degree after stripping zero, multiplicity, stripped zero, V(-inf), V(0), V(+inf))",
                  details, flush=True)
    print(n, *rows, flush=True)
print("passed:", passed, "of 54")
print("first failure (a,b,H(0..floor(d/2)),primitive Q descending,Sturm details):", first_bad)
```
