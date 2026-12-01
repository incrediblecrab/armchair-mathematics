```python
from collections import defaultdict
from functools import cache
from math import comb, factorial
import sympy as sp

x, u = sp.symbols("x u")
R = 11

@cache
def S(n, b):
    if n < 0 or b < 0 or b > n:
        return 0
    if n == 0:
        return int(b == 0)
    return b*S(n-1, b) + S(n-1, b-1)

@cache
def flat_terms(r, k):
    # (upper rank, upper marks, power of g) -> multiplicity before phases.
    terms = defaultdict(int)
    for b in range(r):  # omit the bottom flat
        for z in range(1, r-b+1):
            choices = k if z == 1 else comb(r, z)
            terms[b, b, r-z-b] += choices*S(r-z, b)
        for h in range(min(r-k, b)+1):
            # Exactly h unmarked singletons, by inclusion-exclusion.
            n = sum((-1)**j * comb(r-k-h, j) * S(r-h-j, b-h-j)
                    for j in range(min(r-k-h, b-h)+1))
            terms[b, b-h, r-b] += comb(r-k, h)*n
    return [(b, l, e, n) for (b, l, e), n in terms.items() if n]

def lin(p, a):
    return [v-a*w for v, w in zip([0]+p, p+[0])]

def compute(g):
    H, chi, gam = {(0, 0): [1]}, {(0, 0): [1]}, {}
    for r in range(1, R+1):
        for k in range(int(r == 1), r+1):
            counts = defaultdict(int)
            for b, l, e, n in flat_terms(r, k):
                counts[b, l] += n*g**e
            # F^{-1} H* = Z, where Z_st=(-x)^rank_difference.
            p = [0]*r + [(-1)**r]
            c = [0]*r + [1]
            for (b, l), n in counts.items():
                e = r-b
                for i, a in enumerate(H[b, l]):
                    v = (-1)**(e+1)*n*a
                    for j in range(e+1):
                        p[i+j] += v
                for i, a in enumerate(chi[b, l]):
                    c[i] -= n*a
            expected = [1]
            for a in [1+i*g for i in range(r-1)] + [(r-1)*(g-1)+k]:
                expected = lin(expected, a)
            assert c == expected, (r, k, g, "characteristic", c, expected)
            chi[r, k] = c
            assert p.pop() == 0 and p == p[::-1]
            H[r, k] = p
            rem, a = p[:], []
            for j in range((r-1)//2+1):
                v = rem[j]
                a.append(v)
                for i in range(r-2*j):
                    rem[i+j] -= v*comb(r-1-2*j, i)
            assert not any(rem)
            gam[r, k] = a
    return gam, H

def interpolate(vals):
    # Integer monomial coefficients from values at 0,1,... .
    d, basis, ans = list(vals), [1], [0]*len(vals)
    for j in range(len(vals)):
        if not any(d):
            break
        c, rem = divmod(d[0], factorial(j))
        assert not rem
        for i, v in enumerate(basis):
            ans[i] += c*v
        basis = lin(basis, j)
        d = [v-w for w, v in zip(d, d[1:])]
    while len(ans) > 1 and ans[-1] == 0:
        ans.pop()
    return ans

def ev(p, n):
    v = 0
    for a in reversed(p):
        v = v*n+a
    return v

def det(A):
    A = [row[:] for row in A]
    sign, prev = 1, 1
    for i in range(len(A)-1):
        pivot = next((j for j in range(i, len(A)) if A[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            A[i], A[pivot] = A[pivot], A[i]
            sign = -sign
        v = A[i][i]
        for j in range(i+1, len(A)):
            w = A[j][i]
            for h in range(i+1, len(A)):
                A[j][h] = (A[j][h]*v-w*A[i][h])//prev
        prev = v
    return sign*A[-1][-1]

def signed_psc(a, m):
    # Principal subresultant at index d-m, signed to be positive for
    # positive leading coefficient and d distinct real roots.
    d = len(a)-1
    ap = [i*a[i] for i in range(1, d+1)]
    rows = []
    for p, shifts in ((a, m-1), (ap, m)):
        for s in reversed(range(shifts)):
            rows.append([p[j-s] if 0 <= j-s < len(p) else 0
                         for j in range(d+m-2, d-m-1, -1)])
    return (-1)**(m*(m-1)//2)*det(rows)

def sturm_data(p):
    p = sp.Poly.from_list(p[::-1], x, domain=sp.QQ).sqf_part()
    chain = p.sturm()
    def V(signs):
        s = [v for v in signs if v]
        return sum(a != b for a, b in zip(s, s[1:]))
    return (p.degree(),
            V([sp.sign(q.LC())*(-1)**q.degree() for q in chain]),
            V([sp.sign(q.eval(0)) for q in chain]),
            V([sp.sign(q.LC()) for q in chain]))

samples = [compute(2+j) for j in range(R+2)]
for r in (9, 11):
    d = (r-1)//2
    requested = {0, 1, d, r-1}
    mins, degrees, exceptional, bases = [], [], [], set()
    coeffs_by_k = []
    for k in range(r+1):
        a = [interpolate([samples[n][0][r,k][j] for n in range(r+1)])
             for j in range(d+1)]
        assert all([ev(p, R+1) for p in a] == samples[R+1][0][r,k]
                   for _ in [None])
        coeffs_by_k.append(a)
        a0 = [p[0] for p in a]
        gp = sp.Poly.from_list(a0[::-1], x)
        assert signed_psc(a0, d) == a0[-1]*gp.discriminant()
        base = sturm_data(samples[0][1][r,k])
        bases.add(base)
        if base != (r-1, r-1, 0, 0):
            print("BASE EXCEPTION", r, k, 2, samples[0][1][r,k], base)
        if k == d:
            print("base gamma (ascending)", (r,k,2), a0, flush=True)

        cert = [a[0], a[-1]]
        for m in range(2, d+1):
            bound = (2*m-1)*max(len(p)-1 for p in a)
            vals = [signed_psc([ev(p, n) for p in a], m)
                    for n in range(bound+2)]
            p = interpolate(vals[:-1])
            assert ev(p, bound+1) == vals[-1]
            cert.append(p)
        mins.append([min(p) for p in cert])
        degrees.append([len(p)-1 for p in cert])
        for i, p in enumerate(cert):
            if p[0] > 0 and min(p) >= 0:
                continue
            poly = sp.Poly.from_list(p[::-1], u)
            roots = poly.intervals(inf=0, eps=sp.Rational(1,100))
            exceptional.append((k, i, p[0], len(roots), roots))
            if roots or poly.is_zero:
                print("boundary case gamma in u=g-2", r, k, a, flush=True)
    for label, ks in (("requested", sorted(requested)), ("all", range(r+1))):
        print(r, label, "min shifted coefficients [constant, leading, signed PSCs m=2..d]",
              [min(mins[k][i] for k in ks) for i in range(d+1)])
        print(r, label, "degree ranges", [(min(degrees[k][i] for k in ks),
                                            max(degrees[k][i] for k in ks))
                                           for i in range(d+1)])
    print(r, "all k: base H* (square-free degree, V(-inf), V(0), V(+inf))", bases)
    print(r, "cases needing isolation (k,certificate index,value at 0,root count,intervals)",
          exceptional)
    affine = all(all(ev(coeffs_by_k[k][j], n) ==
                     ev(coeffs_by_k[0][j], n) + k*(ev(coeffs_by_k[1][j], n)-
                                                      ev(coeffs_by_k[0][j], n))
                     for j in range(d+1) for n in range(r+1)) for k in range(r+1))
    print(r, "gamma affine in k:", affine, flush=True)
```
