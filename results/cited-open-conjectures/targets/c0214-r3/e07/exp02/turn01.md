```python
from fractions import Fraction
from math import comb, factorial
import sympy as sp

def ideal_graph(lam):
    cells = [(i, j) for i, c in enumerate(lam, 1)
             for j in range(i + (6 if i == 1 else 0), i + c)]
    ideals = [0]
    for p, (i, j) in enumerate(cells):
        need = sum(1 << z for z, (a, b) in enumerate(cells[:p])
                   if a == i or b == j)
        ideals += [m | (1 << p) for m in ideals if m & need == need]
    index = {m: v for v, m in enumerate(ideals)}
    edges = []
    for p in range(len(cells)):
        bit = 1 << p
        edges.append([(v, index[m | bit]) for v, m in enumerate(ideals)
                      if not m & bit and m | bit in index])
    assert ideals == sorted(ideals) and ideals[-1] == (1 << len(cells)) - 1
    return cells, ideals, edges

def class_samples(cells, ideals, edges, k):
    d, q = len(cells), k - 1
    nmask = 1 << q
    w = [[0] * nmask for _ in ideals]
    w[-1][0] = 1
    # Remove cells carrying label t-q+p in reverse cell order. Each
    # transition between threshold ideals then occurs exactly once.
    for p in reversed(range(q)):
        for (i, j), pairs in reversed(list(zip(cells, edges))):
            h = i - 1 - q + p
            bit = 1 << (h - 1) if i == j and 1 <= h <= q else 0
            for lo, hi in pairs:
                for hit, count in enumerate(w[hi]):
                    w[lo][hit | bit] += count

    low = [1] + [0] * (len(ideals) - 1)
    samples = []
    for t in range(k, k + d + 2):
        for pairs in edges:
            for lo, hi in pairs:
                low[hi] += low[lo]
        samples.append([sum(n * row[(nmask - 1) ^ omitted]
                            for n, row in zip(low, w))
                        for omitted in range(nmask)])
    return samples

def slope(values, k, d):
    delta = list(values)
    harmonic = ans = Fraction(0)
    for j in range(1, d + 1):
        delta = [b - a for a, b in zip(delta, delta[1:])]
        harmonic += Fraction(1, k + j - 1)
        # Derivative of binom(t-k,j) at zero in Newton interpolation.
        ans += (-1)**(j + 1) * comb(k + j - 1, j) * harmonic * delta[0]
    assert len(delta) == 2 and delta[0] == delta[1]
    return ans

def cofactor_predictions(lam):
    s = len(lam)
    x, u = sp.symbols("x u")
    U = []
    for i in range(2, s + 1):
        b = 6 if i == 2 else 1
        U.append([comb(c - b + j - i, j - i) if j >= i and c >= b else 0
                  for j, c in enumerate(lam[1:], 2)])
    P = []
    for j, c in enumerate(lam[1:], 2):
        # x = 1-u; P_j = [z^(c-1)] (1-z)^(2-j)/(1-x*z).
        P.append(x**(c - 1) if j == 2 else
                 sum(comb(j - 3 + c - 1 - m, j - 3) * x**m for m in range(c)))
    a = sp.Matrix([P]) * sp.Matrix(U).inv()
    out = []
    for i in range(3, s + 1):
        signed = (-1)**(1 + i) * a[i - 2]
        prim = sp.Poly((1-u)*u**9*(1-2*u)*signed.subs(x, 1-u), u).integrate()
        out.append(prim.eval(1) - prim.eval(0))
    return out

def strict_chain_polynomial(ideals, d):
    pred = [[j for j in range(i) if ideals[j] & m == ideals[j]]
            for i, m in enumerate(ideals)]
    v = [1] + [0] * (len(ideals) - 1)
    C = []
    t = sp.symbols("t")
    fall = sp.Poly(1, t, domain=sp.QQ)
    F = sp.Poly(0, t, domain=sp.QQ)
    for h in range(1, d + 1):
        v = [sum(v[j] for j in js) for js in pred]
        C.append(v[-1])
        fall *= sp.Poly(t - h + 1, t, domain=sp.QQ)
        F += fall.mul_ground(sp.Rational(v[-1], factorial(h)))
    return C, F

for lam in [(11, 7, 5, 4, 3), (11, 7, 5, 4, 3, 2)]:
    cells, ideals, edges = ideal_graph(lam)
    d, k = len(cells), len(lam) - 1
    samples = class_samples(cells, ideals, edges, k)
    slopes = [slope(col, k, d) for col in zip(*samples)]
    predicted = cofactor_predictions(lam)
    C, F = strict_chain_polynomial(ideals, d)
    assert all(F.eval(t) == sum(row) for t, row in enumerate(samples, k))
    chain_slope = sum(Fraction((-1)**(h-1)*c, h) for h, c in enumerate(C, 1))
    assert chain_slope == sum(slopes) == F.nth(1)

    print("lambda =", lam, "mu = (6,), d =", d, "ideals =", len(ideals))
    print("empty omission:", slopes[0])
    for h, pred in enumerate(predicted, 1):
        measured = slopes[1 << (h-1)]
        print(f"h={h}, pivot={h+2}: filling={measured}, integral={pred}, "
              f"difference={sp.Rational(measured.numerator, measured.denominator)-pred}")
    multi = [v for m, v in enumerate(slopes) if m.bit_count() >= 2]
    print("multiple omissions:", len(multi), "classes; distinct slopes:",
          ", ".join(map(str, sorted(set(multi)))))
    print("total slope =", chain_slope, "ratio to 1/110 =", 110 * chain_slope)
    print("C_1, C_2, C_d =", C[0], C[1], C[-1])
    print("negative coefficients:", [(j, F.nth(j)) for j in range(d+1) if F.nth(j)<0],
          "zero degrees:", [j for j in range(d+1) if F.nth(j)==0])
```
