```python
from collections import Counter
from functools import cache
from math import comb
import sympy as S

# Binary cyclic [23,12,7] Golay generator, extended by even parity at bit 23.
gen = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
words = [0]
for i in range(12):
    words += [w ^ (gen << i) for w in words]
words = sorted(w | ((w.bit_count() % 2) << 23) for w in words)
weights = Counter(w.bit_count() for w in words)
assert weights == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}
B = next(w for w in words if w.bit_count() == 16)
D = [w for w in words if w.bit_count() == 12 and (w & B).bit_count() <= 8]
K = len(D)
assert K == 2128
print("B mask:", hex(B), "eligible dodecads by intersection:", dict(Counter((w & B).bit_count() for w in D)))

# Proposition 6.9, then exact triangular change to the gamma basis.
A = [[1]]
for n in range(1, 9):
    prev = A[-1] + [0]
    A.append([(j+1)*prev[j] + ((n-j)*prev[j-1] if j else 0) for j in range(n)])
@cache
def U(n):
    if n == 9:
        return (0,)*5
    H = [comb(n-1, 9)] + [0]*9
    for j in range(9):
        c = comb(n, j)*comb(n-j-1, 9-j)
        for i, a in enumerate(A[j]):
            for d in range(1, 10-j):
                H[i+d] += c*a
    G = []
    for i in range(5):
        G.append(H[i])
        for j in range(10-2*i):
            H[i+j] -= G[-1]*comb(9-2*i, j)
    assert not any(H)
    return tuple(G)

# Independent Theorem 4.9 calculation from the actual hyperplane size counts.
def flag_gamma(n, blocks):
    hist = Counter(blocks)
    hist[9] += comb(n, 9) - sum(m*comb(s, 9) for s, m in hist.items())
    assert hist[9] >= 0
    beta = []
    for mask in range(512):
        js = [i+1 for i in range(8) if mask >> i & 1][::-1]
        lower = 1
        for a, b in zip(js, js[1:]):
            lower *= comb(a, b)
        j = js[0] if js else 0
        tops = sum(m*comb(s, j) for s, m in hist.items()) if mask & 256 else comb(n, j)
        beta.append(tops*lower)
    for i in range(9):
        for mask in range(512):
            if mask & (1 << i):
                beta[mask] -= beta[mask ^ (1 << i)]
    return tuple(sum(beta[511 ^ s] for s in range(256)
                     if not (s & (s << 1)) and s.bit_count() == i) for i in range(5))

k, t = S.symbols("k t")
def isolate(poly):
    if poly.is_zero:
        return None
    return poly.intervals(inf=0, sup=K, eps=S.Rational(1, 64))

def sturm(g):
    seq = g.sturm()
    def variations(xs):
        signs = [S.sign(x) for x in xs if x != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (variations([(-1)**v.degree()*v.LC() for v in seq]),
            variations([v.eval(0) for v in seq]))

ends, failures = [], []
for p in (0, 1, 4, 16, 64, 256):
    base = tuple(a-b-K*c for a,b,c in zip(U(24+p), U(16+p), U(12)))
    assert base == flag_gamma(24+p, [16+p] + [12]*K)
    for h in (9, 10, 11):
        step = tuple(a-b for a,b in zip(U(12), U(h)))
        end = tuple(b+K*d for b,d in zip(base, step))
        assert end == flag_gamma(24+p, [16+p] + ([h]*K if h > 9 else []))
        ends.extend((base, end))
        G = S.Poly.from_list([b+k*d for b,d in reversed(list(zip(base, step)))], t)
        crit = [isolate(S.Poly(expr, k)) for expr in (G.discriminant(), G.LC(), G.TC())]
        if any(c is None for c in crit):
            sample = range(K+1)
        else:
            cuts = {0, K}
            for c in crit:
                for ((a,b), mult) in c:
                    cuts.update(range(max(0, int(S.floor(a))-1), min(K, int(S.ceiling(b))+1)+1))
            edges = sorted(cuts)
            sample = sorted(cuts | {(a+b)//2 for a,b in zip(edges, edges[1:]) if b-a > 1})
        signatures = set()
        for v in sample:
            g = S.Poly.from_list([b+v*d for b,d in reversed(list(zip(base, step)))], t, domain=S.QQ)
            sig = sturm(g)
            signatures.add(sig)
            if sig[0]-sig[1] != g.sqf_part().degree() or g.TC() == 0:
                failures.append((p,h,v,g.as_expr(),sig))
        print("p,h", (p,h), "critical intervals (disc,lead,const)", crit,
              "Sturm signatures", sorted(signatures), "samples", len(sample))
    if p == 0:
        print("gamma(p=0,k=0)", base)
print("failures", failures[:5], "count", len(failures))

# Seek small common rational separators, certified at both ends of each affine pencil.
def signed(g, q):
    a, b = int(q.p), int(q.q)
    v = sum(c*a**i*b**(4-i) for i,c in enumerate(g))
    return (v > 0) - (v < 0)
grid = sorted({-S.Rational(j,16)*S.Integer(2)**e for e in range(-20,12) for j in range(16,32)})
groups = []
for q in grid:
    signs = {signed(g, q) for g in set(ends)}
    sign = signs.pop() if len(signs) == 1 else 0
    if not groups or groups[-1][0] != sign:
        groups.append((sign, []))
    groups[-1][1].append(q)
print("common sign regions (sign, simplest witness):",
      [(s, min(qs, key=lambda q: abs(q.p)+q.q)) for s,qs in groups if s])
```
