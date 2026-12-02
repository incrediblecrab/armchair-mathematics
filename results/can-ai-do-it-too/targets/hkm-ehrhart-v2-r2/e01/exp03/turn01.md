```python
from fractions import Fraction as Q
from math import comb
import sympy as S

# Independent small-degree check: integer edge-flow balls for K_{d+1}
# with the disjoint edges (0,1),(2,3),...,(d-2,d-1) removed.
# Integral supplies have an integral minimum-cost flow, so these are
# exactly the lattice points of the dilated symmetric edge polytope.
def ehrhart_samples(d):
    n = d + 1
    arcs = [(i, j) for i in range(n) for j in range(n)
            if i != j and not (i < d and j < d and i//2 == j//2)]
    ball = {(0,) * n}
    shell = ball.copy()
    samples = [1]
    for _ in range(d):
        new = set()
        for x in shell:
            a = list(x)
            for i, j in arcs:
                a[i] += 1
                a[j] -= 1
                new.add(tuple(a))
                a[i] -= 1
                a[j] += 1
        shell = new - ball
        ball.update(shell)
        samples.append(len(ball))
    return samples

for d in (2, 4, 6):
    vals = ehrhart_samples(d)
    diffs, row = [], vals
    while row:
        diffs.append(row[0])
        row = [b-a for a, b in zip(row, row[1:])]
    choose, value, derivative = Q(1), Q(diffs[0]), Q(0)
    for j in range(1, d+1):
        choose *= (Q(-1, 4) - j + 1) / j
        value += diffs[j] * choose
        derivative += Q((-1)**(j-1) * diffs[j], j)
    delta = [comb(d,j)**2 - (d*comb(d-2,j-1) if 1 <= j < d else 0)
             for j in range(d+1)]
    assert vals == [sum(delta[j]*comb(s+d-j,d) for j in range(min(s,d)+1))
                    for s in range(d+1)]
    A = [Q(1), Q(1,2)]
    C = A.copy()
    for j in range(2,d+1):
        A.append((Q(2*j-1,2)*A[-1] + (j-1)**2*A[-2])/j**2)
        C.append((C[-1]/2 + (j-1)*C[-2])/j)
    assert value == A[d] + (C[d-2] - C[d-1]/2)/4
    assert derivative == 2*sum(Q(1,j) for j in range(1,d+1))-Q(d,2*(d-1))
    print("edge-flow interpolation:", d, "H(-1/4) =", value, "H'(0) =", derivative)

# Symbolic checks used for all d, without expanding a degree-2^48 polynomial.
n, h, z = S.symbols("n h z", positive=True)
assert S.factor((2*n-1)*(2+2*(h+1/(n-1)))+(n-1)**2*2*h
                -n**2*2*(h+1/(n-1)+1/n)) == 0  # A'_n(0)=2 harmonic(n)
assert S.factor((1+z)**2-(1-z)**2-4*z) == 0    # cross-polytope series difference
print("central-binomial induction surplus:",
      S.factor(((2*n+1)/(2*n+2))**2-n/(n+1)))
print("quarter-product induction surplus:",
      S.factor((1+1/(4*n))**4-(1+1/n)))

m = 6
d = 2**(8*m)
k = (d-2)//2
threshold = Q(1, 32*2**(2*m))
# H(-1/4) > (k+1)^(1/4)/(16 sqrt(2k)); compare by fourth powers.
lower4 = Q(k+1, 16**4*(2*k)**2)
# Under R-rootedness H(-1/4) <= exp(3/16)*d^(-3/8)
# and exp(3/16) < 1/(1-3/16) = 16/13.
upper = Q(16, 13*2**(3*m))
assert lower4 > threshold**4 and upper < threshold
print("d =", d, "two-vertex parts =", d//2, "singleton parts = 1")
print("lower fourth power / threshold^4 =", lower4/threshold**4)
print("threshold =", threshold, "R-rooted upper bound =", upper)
print("uniform lower / R-rooted upper =", "13*2^(m-6)/8")
```
