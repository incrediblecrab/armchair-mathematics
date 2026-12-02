```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import comb, factorial
import sympy as S

y = S.Symbol("y")
ms = (4, 6, 8, 10, 12, 16)
Nmax = 3 * max(ms) + 2
D = Nmax - 1

# W[a][p][n] counts signed integer a-vectors with positive mass p
# and negative mass n. A new coordinate is zero, positive, or negative.
base = [[0] * (D + 1) for _ in range(D + 1)]
base[0][0] = 1
W = [base]
for a in range(Nmax):
    cols = [0] * (D + 1)
    nxt = []
    for row in W[-1]:
        left = 0
        newrow = []
        for n, b in enumerate(row):
            newrow.append(b + left + cols[n])
            left += b
            cols[n] += b
        nxt.append(newrow)
    W.append(nxt)

@cache
def loss(N, a):
    d = N - 1
    diff = [0] * (d + 2)
    A, B = W[a], W[N-a]
    for j in range(1, d + 1):
        for p in range(1, j + 1):
            for n in range(j + 1 - p, j + 1):
                count = A[p][n] * B[j-p][j-n]
                # This part violates the bound precisely for j <= s < p+n.
                diff[j] += count
                diff[min(p+n, d+1)] -= count
    return list(accumulate(diff))[:d+1]

@cache
def graph(parts):
    N = sum(parts)
    d = N - 1
    H = list(accumulate(W[N][j][j] for j in range(d + 1)))
    # With total absolute mass <= 2s, violations by two parts are disjoint.
    for a, copies in Counter(parts).items():
        H = [h - copies*b for h, b in zip(H, loss(N, a))]
    assert H[0] == 1 and H[1] == 1 + N*N - sum(a*a for a in parts)

    hstar = [sum((-1)**(j-k) * comb(N, j-k) * H[k] for k in range(j+1))
             for j in range(d+1)]
    assert hstar == hstar[::-1]

    # Newton interpolation in x=2s+1, clearing denominators by 2^d d!.
    centered = [0] * (d+1)
    basis = [1]
    diff = H
    for k in range(d+1):
        c = diff[0] * 2**(d-k) * (factorial(d)//factorial(k))
        for r, b in enumerate(basis):
            centered[r] += c*b
        basis = [u-(2*k+1)*v for u, v in zip([0]+basis, basis+[0])]
        diff = [v-u for u, v in zip(diff, diff[1:])]
    assert centered[d] > 0 and not any(centered[(d+1)%2::2])
    rot = [0] * (d+1)
    for r in range(d%2, d+1, 2):
        rot[r] = (-1)**((d-r)//2) * 2**r * centered[r]
    F = S.Poly.from_list(rot[::-1], y, domain=S.ZZ).primitive()[1]
    return F, hstar[:d//2+1]

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(F, t):
    # Return (multiplicity, V(-infty), V(t), V(+infty)) per squarefree factor.
    data = []
    for p, mult in F.sqf_list()[1]:
        seq = [p, p.diff()]
        while seq[-1].degree() > 0:
            b = seq[-1]
            # Positive leading coefficient makes prem a positive multiple of rem.
            r = -seq[-2].prem(b if b.LC() > 0 else -b)
            assert not r.is_zero
            seq.append(r.primitive()[1])
        data.append((mult,
                     variations([(-1)**z.degree()*z.LC() for z in seq]),
                     variations([z.eval(t) for z in seq]),
                     variations([z.LC() for z in seq])))
    return data

def cut_between(lo, hi):
    if lo == hi:
        return lo
    assert lo < hi
    for den in (1, 2, 3, 4, 5, 8, 10, 16, 20, 32, 50, 100, 1000):
        t = S.Rational(S.floor(lo*den)+1, den)
        if t < hi:
            return t
    return (lo+hi)/2

def milli_bounds(iv):
    return int(S.floor(1000*iv[0])), int(S.ceiling(1000*iv[1]))

printed = set()
outcomes = Counter()
for m in ms:
    for q in (m, m+1, m+2):
        F, hf = graph((q, m, m))
        G, hg = graph((q-1, m, m))
        # Joint rational isolation distinguishes common roots from close roots.
        rows = S.polys.polytools.intervals(
            [F.as_expr(), G.as_expr()], eps=S.Rational(1, 5000))
        totals = [sum(idx.get(k, 0) for iv, idx in rows) for k in (0, 1)]
        outer = [milli_bounds(next(iv for iv, idx in reversed(rows) if k in idx))
                 if totals[k] else None for k in (0, 1)]
        t = None
        if totals != [F.degree(), G.degree()]:
            status = "off-line roots"
        else:
            nf = ng = 0
            strict = True
            for j in range(len(rows)-1, -1, -1):
                iv, idx = rows[j]
                nf += idx.get(0, 0)
                ng += idx.get(1, 0)
                strict &= sum(idx.values()) == 1
                if ng > nf:
                    assert j > 0
                    t = cut_between(rows[j-1][0][1], iv[0])
                    assert F.eval(t) != 0 and G.eval(t) != 0
                    break
            if t is not None:
                status = "reversal"
            else:
                # By reflection, a tail excess nf-ng > 1 would give ng > nf
                # at the reflected cut, which the scan would have found.
                status = "strict interlacing" if strict else "weak interlacing"
        outcomes[status] += 1
        print("m,q", (m,q), status, "real counts (large,small)", totals,
              "outer y brackets in units of 1/1000 (large,small)", outer,
              "cut", t, flush=True)
        if status in ("off-line roots", "reversal") and status not in printed:
            printed.add(status)
            u = t if t is not None else S.Rational(1,3)
            for name, P, h in (("large", F, hf), ("small", G, hg)):
                data = sturm(P, u)
                real = sum(e*(vm-vp) for e, vm, vt, vp in data)
                above = sum(e*(vt-vp) for e, vm, vt, vp in data)
                assert real == totals[0 if name == "large" else 1]
                print("CERT", name, "degree", P.degree(), "first half h* incl middle",
                      h, "cut", u, "Sturm (mult,V-,Vcut,V+)", data,
                      "roots above cut", above, flush=True)
print("SUMMARY", dict(outcomes))
```
