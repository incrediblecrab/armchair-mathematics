```python
from math import comb
from collections import Counter
import sympy as sp

Q, t = sp.symbols("q t")

def chow_table(q, R):
    one = q**0
    zero = one - one
    powers = [q**i for i in range(R*R + 1)]
    C = [[one]]
    for n in range(1, R+1):
        C.append([one] + [C[n-1][j-1] + powers[j]*C[n-1][j]
                          for j in range(1, n)] + [one])
    F, H, gamma = {}, {}, {}
    for d in range(1, R+1):
        for b in range(d):
            f, h = [zero]*(d+1), [zero]*d
            for j in range(d):
                if j == 0:
                    row = [one]
                else:
                    row = [zero]*(j+1)
                    for i in range(max(0, j-d+b), min(b, j-1)+1):
                        count = powers[(b-i)*(j-i)] * C[b][i] * C[d-b][j-i]
                        for l, a in enumerate(F[j,i]):
                            row[l] += count*a
                gap = d-j
                sign = (-1)**(gap+1)
                # Prop. 4.7 cancels the last shift of each Prop. 4.6 term.
                for l, a in enumerate(row):
                    a = sign*a
                    for u in range(gap):
                        f[l+u] += a
                        h[l+u] += a
                    f[l+gap] += a
            assert h == h[::-1] and f == f[::-1]
            assert h[0] == sum((-1)**i*C[b][i]*powers[comb(d-i,2)]
                               for i in range(b+1))
            F[d,b], H[d,b] = f, h
            g = []
            for l in range((d-1)//2+1):
                g.append(h[l] - sum(a*comb(d-1-2*i, l-i) for i,a in enumerate(g)))
            gamma[d,b] = g
    return H, gamma

def variations(signs):
    s = [a for a in signs if a]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm_negative(g):
    P = sp.Poly.from_list(g[::-1], gens=t, domain=sp.ZZ)
    A = P.sqf_part()
    degree = A.degree()
    B = A.diff()
    sequence = [A]
    while not B.is_zero:
        sequence.append(B)
        R = -A.prem(B if B.LC() > 0 else -B)
        A, B = B, R.primitive()[1]
    left = variations([(-1)**p.degree()*sp.sign(p.LC()) for p in sequence])
    right = variations([sp.sign(p.TC()) for p in sequence])
    return degree, left, right

H, gamma = chow_table(sp.Poly(Q, Q, domain=sp.ZZ), 6)
for r in (5,6):
    for k in range(1,r):
        a,b,c = gamma[r,k]
        delta = b*b - 4*a*c
        shifted = delta.shift(2)
        print("symbolic", (r,k), "Delta =", sp.factor(delta.as_expr()),
              "Delta(2) =", delta.eval(2), "min coeff of Delta(q+2) =",
              min(shifted.all_coeffs()), flush=True)
        if min(shifted.all_coeffs()) <= 0:
            print("isolating intervals:", delta.intervals(inf=2, eps=sp.Rational(1,1000)))

stats = {r: Counter() for r in range(7,15)}
for q in (2,3,4,5,8,16,64):
    H, gamma = chow_table(q, 14)
    if q == 2:
        assert H[3,2] == [3,11,3]
        print("AG(4,2): H ascending", H[5,4], "gamma", gamma[5,4], flush=True)
    for r in stats:
        for k in range(1,r):
            g = gamma[r,k]
            assert all(a > 0 for a in g)
            degree,L,V = sturm_negative(g)
            stats[r][(len(g)-1, degree, L, V)] += 1
            if L-V < degree:
                print("COUNTEREXAMPLE (r,k,q)", (r,k,q), "H ascending", H[r,k],
                      "gamma ascending", g, "square-free degree, variations", (degree,L,V),
                      flush=True)
for r,s in stats.items():
    print("rank", r, "(degree, square-free degree, V(-inf), V(0)): multiplicity", dict(s))
```
