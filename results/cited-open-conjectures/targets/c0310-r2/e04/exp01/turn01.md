```python
from fractions import Fraction
from itertools import permutations
from math import factorial, prod

I = tuple(range(7))
perms = [(p, sum(p[i] > p[j] for i in I for j in range(i + 1, 7)) % 2)
         for p in permutations(I)]
steps = [(s.bit_count(), j, s | (1 << j), s, (s >> (j + 1)).bit_count() % 2)
         for s in range(127) for j in I if not (s >> j) & 1]

def parity_sums(A):
    e, o = [0] * 128, [0] * 128
    e[0] = 1
    for i, j, dest, src, flip in steps:
        x = A[i][j]
        a, b = (o[src], e[src]) if flip else (e[src], o[src])
        e[dest] += a * x
        o[dest] += b * x
    return e[-1], o[-1]

def interpolate(values):
    # Newton coefficients at 0,1,...,D in the monic falling-factorial basis.
    v, newton, fact = list(values), [], 1
    for k in range(len(values)):
        if k:
            fact *= k
        a, rem = divmod(v[0], fact)
        assert rem == 0
        newton.append(a)
        v = [y - x for x, y in zip(v, v[1:])]
    p = [newton[-1]]
    for k in reversed(range(len(newton) - 1)):
        p = ([newton[k] - k * p[0]]
             + [p[j - 1] - k * p[j] for j in range(1, len(p))]
             + [p[-1]])
    return p

def test(q, control):
    J = (q-2, q-1, 2*q-5, 2*q-4, 2*q-3, 4*q-7, 4*q-6+control)
    D = sum(I) + sum(J)
    indices = sorted({i+j for i in I for j in J})
    ev, od = [], []
    # Evaluation on D+1 points is an exact representation for the final
    # polynomials: every permutation product has degree D.
    for t in range(D + 1):
        C = {n: prod(h + (n+1-h)*t for h in range(1, n+1)) for n in indices}
        a, b = parity_sums([[C[i+j] for j in J] for i in I])
        ev.append(a)
        od.append(b)
    E, O = interpolate(ev), interpolate(od)
    assert E == E[::-1] and O == O[::-1] and min(E) > 0 and min(O) > 0
    det = [a-b for a, b in zip(E, O)]
    per = [a+b for a, b in zip(E, O)]
    assert det[0] == prod(factorial(j) for j in J) * prod(
        y-x for i, x in enumerate(J) for y in J[i+1:])

    # Independent parity check via all 7! products, using C_n(1)=(n+1)^n.
    at_one, matches = [0, 0], []
    for p, sign in perms:
        ns = [i + J[p[i]] for i in I]
        at_one[sign] += prod((n+1)**n for n in ns)
        matches.append((sum((n+1) % q == 0 for n in ns), sign))
    assert at_one == [sum(E), sum(O)]
    if not control:
        assert matches.count((7, 1)) == 1 and sum(m >= 6 for m, _ in matches) == 1
    else:
        assert max(m for m, _ in matches) < 7

    H = range(D//2 + 1)
    neg = [k for k in H if det[k] < 0]
    best = 1
    for k in range(2, D//2 + 1):
        if det[k] * per[best] < det[best] * per[k]:
            best = k
    ties = [k for k in range(1, D//2 + 1)
            if det[k] * per[best] == det[best] * per[k]]
    ratio = Fraction(det[best], per[best])
    print("q", q, "control", control, "J", J, "D", D,
          "half_checked", len(H), "half_negative", len(neg),
          "half_zero", sum(det[k] == 0 for k in H),
          "strict_rise_to_middle", all(det[k] > det[k-1] for k in H if k),
          "interior_min_at", ties, "min_ratio", ratio,
          "approx", f"{float(ratio):.10g}", flush=True)
    if neg:
        k = neg[0]
        print("COUNTEREXAMPLE", (q, I, J, k, det[k]), flush=True)
    if q == 11 and not control:
        print("aligned q=11 sample: c_1 =", det[1], flush=True)
    return ratio

for q in (11, 17, 23, 31):
    aligned, control = test(q, 0), test(q, 1)
    print("q", q, "aligned/control minimum ratio:",
          f"{float(aligned/control):.10g}",
          "exact comparison:", "<" if aligned < control else ">" if aligned > control else "=",
          flush=True)
```
