```python
from fractions import Fraction as Q
from math import comb

# Check the matching correction independently against integer edge-flow balls.
# Incidence matrices are totally unimodular, so these count the lattice points.
for d in (2, 4, 6):
    n = d + 1
    arcs = [(i, j) for i in range(n) for j in range(n)
            if i != j and not (i < d and j < d and i//2 == j//2)]
    ball = shell = {(0,) * n}
    counts = [1]
    for s in range(1, d + 1):
        reach = set()
        for x in shell:
            a = list(x)
            for i, j in arcs:
                a[i] += 1
                a[j] -= 1
                reach.add(tuple(a))
                a[i] -= 1
                a[j] += 1
        shell = reach - ball
        ball = ball | shell
        counts.append(len(ball))
    delta = [comb(d, i)**2 - (d*comb(d-2, i-1) if 0 < i < d else 0)
             for i in range(d+1)]
    assert counts == [sum(h*comb(s+d-i, d) for i, h in enumerate(delta))
                      for s in range(d+1)]
    row, value, slope, basis = counts, Q(1), Q(0), Q(1)
    for i in range(1, d+1):
        row = [b-a for a, b in zip(row, row[1:])]
        basis *= (Q(-1, 4)-i+1)/i
        value += basis*row[0]
        slope += Q((-1)**(i-1)*row[0], i)
    A, C = [Q(1), Q(1, 2)], [Q(1), Q(1, 2)]
    for i in range(2, d+1):
        A.append((Q(2*i-1, 2)*A[-1] + (i-1)**2*A[-2])/i**2)
        C.append((C[-1]/2 + (i-1)*C[-2])/i)
    assert value == A[d] + (C[d-2]-C[d-1]/2)/4
    assert slope == 2*sum(Q(1, j) for j in range(1, d+1))-Q(d, 2*(d-1))
    print("d =", d, "H(-1/4) =", value, "H'(0) =", slope)

# The certificate works with fourth powers, so no fractional powers, logarithms,
# enormous coefficients, or approximated roots are needed in this computation.
m = 6
d = 1 << (8*m)
k = d//2 - 1
threshold = Q(1, 32 * 2**(2*m))
lower4 = Q(k+1, 16**4 * (2*k)**2)
upper = Q(16, 13 * 2**(3*m))
assert lower4 / threshold**4 == 8*Q(d, d-2)**2 > 8
assert threshold / upper == Q(13, 8) * 2**(m-6) > 1
print("d =", d, "size-2 parts =", d//2, "size-1 parts = 1")
print("actual lower bound^4 / threshold^4 =", lower4 / threshold**4)
print("threshold =", threshold, "hypothetical R-rooted upper bound =", upper)
print("uniform ratios: lower^4 / threshold^4 = 8*(d/(d-2))^2;",
      "threshold / upper = (13/8)*2^(m-6)")
```
