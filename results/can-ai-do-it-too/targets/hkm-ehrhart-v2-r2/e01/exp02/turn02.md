```python
from fractions import Fraction
from math import factorial

# At x=1+u modulo u^2, store (value, derivative).
# Scale the rotated Example 3.5 polynomial by (d!)^2 and the
# rotated Example 3.3 polynomial by d! to make both recurrences integral.
A = [(1, 0), (2, 2)]
C = A.copy()
for d in range(2, 51):
    for seq, b, c in ((A, 4*d-2, (d-1)**4), (C, 2, (d-1)**2)):
        v, dv = seq[-1]
        w, dw = seq[-2]
        seq.append((b*v-c*w, b*(v+dv)-c*dw))

def jet(d, r):
    # The 2r disjoint oriented missing-edge caps each have Ehrhart
    # series t*(1+t)^(d-2)/(1-t)^(d+1). Before rotation their total
    # is r/2 times (H_cross[d] - H_cross[d-2]).
    h = factorial(d)
    return tuple(Fraction(2*A[d][j] - r*h*(C[d][j] + d*(d-1)*C[d-2][j]),
                          2*h*h) for j in (0, 1))

f, df = jet(50, 19)
g, dg = jet(49, 18)
W = df*g - f*dg
for name, value in (("f(1)", f), ("f'(1)", df), ("g(1)", g),
                    ("g'(1)", dg), ("W(1)", W)):
    print(name, "=", value)
print("floor(2048 W(1)) =", (2048*W.numerator)//W.denominator)
```
