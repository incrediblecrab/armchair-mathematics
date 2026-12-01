```python
from math import comb, gcd
from collections import Counter
from fractions import Fraction

def primitive(p):
    while p and not p[-1]:
        p.pop()
    d = gcd(*p)
    return [v // d for v in p] if d > 1 else p

def sturm(p):
    p = primitive(list(p))
    seq = [p]
    b = primitive([i*p[i] for i in range(1, len(p))])
    while b:
        seq.append(b)
        a = p[:]
        lc = abs(b[-1])
        while len(a) >= len(b):
            shift = len(a) - len(b)
            u = a[-1] if b[-1] > 0 else -a[-1]
            a = [lc*v for v in a]
            for i, v in enumerate(b):
                a[shift+i] -= u*v
            a = primitive(a)
        p, b = b, [-v for v in a]
    return seq

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def certificate(g):
    seq = sturm(g)
    Q = seq[0]
    if len(seq[-1]) > 1:
        from sympy import Poly, symbols, QQ
        p = Poly.from_list(g[::-1], gens=symbols('z'), domain=QQ)
        q = p.sqf_part().clear_denoms(convert=True)[1]
        Q = list(map(int, reversed(q.all_coeffs())))
        seq = sturm(Q)
        assert len(seq[-1]) == 1
    vm = variations(p[-1] * (-1)**(len(p)-1) for p in seq)
    v0 = variations(p[0] for p in seq)
    return len(Q)-1, vm, v0

assert certificate([1, 0, 1]) == (2, 1, 1)
assert certificate([1, 2, 1]) == (1, 1, 0)

R = 16
summary = Counter()
failures = 0
prev_ratio = {}
decreases = Counter()
for q in (2, 3, 4, 5, 8, 16):
    G = [[0]*(R+1) for _ in range(R+1)]
    G[0][0] = 1
    for n in range(1, R+1):
        G[n][0] = 1
        for h in range(1, n+1):
            G[n][h] = G[n-1][h-1] + q**h * G[n-1][h]

    F = {(0, 0, 0): [1]}
    chains = {(0, 0, 0): 1}
    full_flags = 1
    stats = Counter()
    for r in range(1, R+1):
        full_flags *= G[r][1]
        for c in range(r+1):
            for b in range(r-c+1):
                a = r-c-b
                W = (c, b, a)
                if a == 0 and b != 0:
                    continue
                sums = [[0]*(d+1) for d in range(r)]
                counts = [0]*r
                flags = 0
                for i in range(c+1):
                    for j in range(b+1):
                        for k in range(a+1):
                            d = i+j+k
                            if d == r or (k == 0 and j != 0):
                                continue
                            U = (i, j, k)
                            m = G[c][i]*G[b][j]*G[a][k]*q**((c-i)*j+(c+b-i-j)*k)
                            counts[d] += m
                            if d == r-1:
                                flags += m*chains[U]
                            for h, v in enumerate(F[U]):
                                sums[d][h] += m*v
                assert counts == [G[r][d]-G[c+b][d]+G[c][d] for d in range(r)]
                chains[W] = flags

                f, shifted, unshifted = ([0]*(r+1) for _ in range(3))
                for d, row in enumerate(sums):
                    gap = r-d
                    sign = (-1)**gap
                    for h, v in enumerate(row):
                        u = sign*v
                        shifted[h+gap] += u
                        unshifted[h] += u
                        for e in range(h, h+gap+1):
                            f[e] -= u
                F[W] = f
                h_ext = [u+v for u, v in zip(f, shifted)]
                assert h_ext[-1] == 0
                H = h_ext[:-1]
                assert [u+v for u, v in zip(f, unshifted)] == [0]+H
                assert H == H[::-1] and f == f[::-1]
                if b == 0:
                    assert flags == full_flags and H[0] == q**comb(r, 2)
                if (q, r, c+b, c) == (2, 3, 2, 0):
                    assert H == [3, 11, 3]
                if r < 5 or b == 0:
                    continue

                n = r-1
                rem = H[:]
                g = []
                for i in range(n//2+1):
                    v = rem[i]
                    g.append(v)
                    for j in range(n-2*i+1):
                        rem[i+j] -= v*comb(n-2*i, j)
                assert not any(rem) and min(g) >= 0 and g[0] > 0
                while g[-1] == 0:
                    g.pop()
                degQ, vm, v0 = certificate(g)
                stats[len(g)-1, degQ, vm, v0] += 1
                if vm-v0 != degQ:
                    failures += 1
                    if failures <= 3:
                        print("FAIL (q,r,s,t)", (q,r,c+b,c), "H ascending", H,
                              "gamma ascending", g, "degQ,V-,V0", (degQ,vm,v0), flush=True)
                key = (r,c+b,c)
                ratio = Fraction(g[1],g[0])
                if key in prev_ratio:
                    decreases[q] += int(ratio < prev_ratio[key])
                prev_ratio[key] = ratio
                if key == (5,4,2):
                    print("sample", (q,*key), "gamma1/gamma0", ratio,
                          "certificate", (degQ,vm,v0), "H,g" if q == 2 else "",
                          (H,g) if q == 2 else "", flush=True)
    assert sum(stats.values()) == sum(comb(r,2) for r in range(5,R+1))
    summary.update(stats)
    print("q", q, "tested", sum(stats.values()), "stats", sorted(stats.items()), flush=True)
print("TOTAL", sum(summary.values()), "failures", failures, "stats", sorted(summary.items()))
print("strict decreases in gamma1/gamma0 vs preceding q:", dict(decreases))
```
