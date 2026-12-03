```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb, gcd

# [w^D] ((x+w)/(1-w^2))^K, through x^cap.
def level(K, D, cap):
    terms = []
    for a in range(min(K, cap) + 1):
        m = D - K + a
        if m >= 0 and m % 2 == 0:
            terms.append((a, comb(K, a) * comb(K + m//2 - 1, m//2)))
    return terms

# Lagrange extraction for the first-block series at z=1.
def first_block(r, cap):
    F = Counter()
    for E in range(1, r + 1):
        O = r + 1 - E
        ys = level(O, E - 1, O)
        for a, v in level(E, O, cap):
            for b, w in ys:
                q, rem = divmod(v*w, E)
                assert rem == 0
                F[a, b] += q
    return F

def mul(P, Q):
    R = Counter()
    for (a, b), v in P.items():
        for (c, e), w in Q.items():
            R[a+c, b+e] += v*w
    return R

# S[k] holds [u^k](A,B,C) at z=1. Each entry is homogeneous
# of degree k+1 before specializing, so its z exponent is recoverable.
S = [[{(1, 0): 1}, {(0, 1): 1}, {(0, 0): 1}]]
for k in range(1, 4):
    row = []
    for p, q in ((1, 2), (0, 2), (0, 1)):
        R = Counter()
        for j in range(k):
            R.update(mul(S[j][p], S[k-1-j][q]))
        row.append(R)
    S.append(row)

# Normalized Taylor kernels: select a group of old vertices receiving
# nonempty forests, subtract their old weights, and insert the forests.
def kernels(k):
    out = []
    for counts in product(range(k+1), repeat=3):
        m = sum(counts)
        if not 1 <= m <= k:
            continue
        kinds = [s for s in range(3) for _ in range(counts[s])]
        K = Counter()
        for orders in product(range(1, k+1), repeat=m):
            if sum(orders) != k:
                continue
            R = {(-counts[0], -counts[1]): 1}
            for s, j in zip(kinds, orders):
                R = mul(R, S[j][s])
            K.update(R)
        out.append((*counts, list(K.items())))
    return out

K = {k: kernels(k) for k in (3, 1, 2)}

def append(F, n, k, cap):
    G = Counter()
    for (a, b), v in F.items():
        c = n + 1 - a - b
        assert c >= 0
        for i, j, l, shifts in K[k]:
            if i > a or j > b or l > c:
                continue
            w = v * comb(a, i) * comb(b, j) * comb(c, l)
            for (dx, dy), mult in shifts:
                if a + dx <= cap:
                    G[a+dx, b+dy] += w*mult
    return G

def transform(P):
    d = len(P) - 1
    assert d % 2 == 0 and P == P[::-1]
    k = d//2
    R, H = P[:], [0]*(k+1)
    for j in range(k+1):
        v = H[k-j] = R[j]
        for m in range(d-2*j+1):
            R[j+m] -= v*comb(d-2*j, m)
    assert not any(R)
    assert H[0] == (-1)**k * sum((-1)**j*v for j,v in enumerate(P))
    assert sum(v*4**j for j,v in enumerate(H)) == sum(P) > 0
    return H

# Primitive integer Sturm chain. Every remainder rescaling is positive.
def primitive(p):
    while p and not p[-1]:
        p.pop()
    return [v//g for g in [gcd(*p)] for v in p] if p else []

def negrem(p, q):
    r = p[:]
    if q[-1] < 0:
        q = [-v for v in q]
    while r and len(r) >= len(q):
        g = gcd(q[-1], r[-1])
        a, b = q[-1]//g, r[-1]//g
        offset = len(r) - len(q)
        r = [a*v for v in r]
        for j, v in enumerate(q):
            r[offset+j] -= b*v
        r = primitive(r)
    return [-v for v in r]

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def sturm(H):
    p = primitive(H[:])
    seq = [p]
    q = primitive([j*p[j] for j in range(1, len(p))])
    while q:
        seq.append(q)
        p, q = q, negrem(p, q)
    def near_zero(f, side):
        j = next(j for j,v in enumerate(f) if v)
        return f[j]*side**j
    return (
        variations(f[-1]*(-1)**(len(f)-1) for f in seq),
        variations(near_zero(f, -1) for f in seq),
        variations(near_zero(f, 1) for f in seq),
        variations(sum(v*4**j for j,v in enumerate(f)) for f in seq),
    )

first = {r: first_block(r, r+1 if r == 24 else 13) for r in range(1, 81)}
# One untruncated control in the actual search range. At each block the
# number of forests on n+1 sites is [u^k]Catalan(u)^(n+1).
control = first[24]
n = 24
assert sum(control.values()) == comb(2*n, n)//(n+1)
for k in (3, 1, 2):
    expected = sum(control.values()) * ((n+1)*comb(n+2*k, k)//(n+k+1))
    control = append(control, n, k, n+k+1)
    assert sum(control.values()) == expected
    n += k

stats = defaultdict(Counter)
samples, hits, anomalies = [], [], []
ratios = defaultdict(list)
for r in range(24, 81):
    F = {ab:v for ab,v in first[r].items() if ab[0] <= 13}
    n = r
    for k, cap in ((3, 10), (1, 9), (2, 7)):
        F = append(F, n, k, cap)
        n += k
    if r == 24:
        assert F == {ab:v for ab,v in control.items() if ab[0] <= 7}
    for a,b in F:
        assert a % 2 == 1-n%2 and b % 2 == n%2
    for i in range(4):
        d = n//2 - i
        if d % 2:
            continue
        P = [F.get((2*i+1-n%2, 2*j+n%2), 0) for j in range(d+1)]
        if not any(P):
            stats[i]["zero_rows"] += 1
            continue
        H = transform(P)
        V = sturm(H)
        neg, unit = V[0]-V[1], V[2]-V[3]
        s = stats[i]
        s.update(rows=1, nominal_H_degree=d//2, negative_H_roots=neg,
                 open_0_4_roots=unit, H0_positive=int(H[0]>0),
                 full_simple_negative_P=int(P[0]>0 and neg==d//2))
        ratios[i, r%4].append((r, Fraction(H[0], sum(P))))
        if unit:
            hits.append((r, i, P, H, V))
        elif neg != d//2 or not P[0]:
            anomalies.append((r, i, P, H, V))
        if (r,i) in ((24,3), (80,1)):
            samples.append((r, i, d, H[0], sum(P), V))
print("Per i:", {i:dict(s) for i,s in sorted(stats.items())})
print("Samples (r,i,d,H(0),H(4),V[-inf,0-,0+,4]):", samples)
print("Unit-pair hits:", len(hits), "first two (P,H ascending):", hits[:2])
print("Other rows not certified simple negative:", len(anomalies), anomalies[:1])
for key, data in sorted(ratios.items()):
    dec = sum(a[1]>b[1] for a,b in zip(data, data[1:]))
    print("(i,r mod 4)", key, "H(0)/H(4) decreases:", dec, "of", len(data)-1)
```
