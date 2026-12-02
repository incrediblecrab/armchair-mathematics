```python
from fractions import Fraction as Q
from math import comb

# A[d] and C[d] store (value, derivative) at x=1 of
# i^(-d) H(-1/2 + i*x) for the complete graph and cross polytope.
A = [(Q(1), Q(0)), (Q(2), Q(2))]
C = A.copy()
for d in range(2, 51):
    for seq, a in ((A, Q(2*d-1, d*d)), (C, Q(1, d))):
        v, dv = seq[-1]
        w, dw = seq[-2]
        seq.append((2*a*v - (1-a)*w, 2*a*(v+dv) - (1-a)*dw))

def jet(d, r):
    # Removing a matching of size r subtracts 2*r*t*(1+t)^(d-2)
    # from h*, hence subtracts r/2*(H_C[d] - H_C[d-2]) from H.
    # Rotation introduces a minus sign on the degree-(d-2) term.
    return tuple(A[d][j] - Q(r, 2)*(C[d][j] + C[d-2][j])
                 for j in (0, 1))

def cross_count(k, s):
    return sum(2**j * comb(k, j) * comb(s, j)
               for j in range(min(k, s)+1))

for d, r in ((50, 19), (49, 18)):
    # Verify the correction at d+1 integer dilations. For one oriented
    # missing edge, fixing total positive mass M=s-q leaves a vector of
    # d-1 other coordinates with l1 norm <= s-1-2q in the excluded cap.
    for s in range(d+1):
        cap = sum(cross_count(d-1, s-1-2*q) for q in range((s+1)//2))
        assert 4*cap == cross_count(d, s) - cross_count(d-2, s)
    print(f"d={d}, r={r}: value and derivative =", *jet(d, r), sep="\n")

f, df = jet(50, 19)
g, dg = jet(49, 18)
W = df*g - f*dg
print("W(1) =", W)
print("floor(2048 W(1)) =", (2048*W)//1)
```
