```python
from fractions import Fraction as F
from math import prod

# Uniform certificate for the same two actions, for all m >= 5.
# Work in H = O(Q) for the sign opposite to the action being tested.
# C = ker(h-I), X = |C|, a = number of nonzero singular vectors in C.
# If C=0 or C is a singular line, all fixed refinements have Q's sign;
# their multiplicities are respectively 1 and 2.

def independent(x, j):
    return prod(x - 2**i for i in range(j))

def orbit_mean(j, marked):
    # Unmarked: mean of independent(X,j).
    # Marked: mean of a * independent(X/2,j), choosing a singular
    # nonzero first vector and taking the other vectors modulo its line.
    # Witt extension identifies ordered independent tuple orbits with
    # quadratic forms on the tuple coordinates.
    k = j + int(marked)
    forms = 2**(k*(k+1)//2)
    if marked:
        return F(forms, 2 * 2**j)  # Q(first)=0; 2**j choices of lifts
    return F(forms)

# These means hold separately on each Dickson parity. For k <= 4,
# embed any k-dimensional quadratic form x^t A x as (x,Ax) in k
# hyperbolic planes. Both ambient signs at m >= 5 leave a nonsingular
# vector orthogonal to the tuple. Its transvection fixes the tuple
# pointwise and interchanges the two parities of dim C.
def P(x):
    return F((4-x)*(16-x)*(64-x), 3*15*63)

# For x=4**i, P(x) <= 1_{i=0}: roots at 4,16,64, then negative.
# Use x=X on even parity and x=X/2 on odd parity, with weight a.
coeff = []
for j in range(4):
    x = 2**j
    residual = P(x) - sum(c*independent(x, i) for i, c in enumerate(coeff))
    coeff.append(residual / independent(x, j))

means = []
for marked in (False, True):
    moments = [orbit_mean(j, marked) for j in range(4)]
    means.append(sum(c*v for c, v in zip(coeff, moments)))
    print("marked =", marked, "tuple means =", list(map(str, moments)),
          "polynomial mean =", means[-1])

# Each parity has mass 1/2. A singular line contributes with reciprocal
# multiplicity 1/2 when passing from H to the whole symplectic group.
bound = means[0]/2 + means[1]/4
print("uniform lower bound =", bound)
print("exact excess over 89/325 =", bound - F(89, 325))
assert bound > F(89, 325)
```
