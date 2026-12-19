```python
import sympy as s
from itertools import product

# x,y,z are the reciprocal square roots of the old root degree,
# replacement root degree (2), and unchanged exterior degree.
x,y,z,I,J,T = s.symbols("x y z I J T", real=True)
q = 1/s.sqrt(2)
old_minus_new = (I+x*z)-(J+y*z)
augmented_difference = (I+x*q+q)-(J+y*q+q)
assert s.simplify(old_minus_new-augmented_difference-(y-x)*(q-z)) == 0
h = s.symbols("h", integer=True, positive=True)
path_R = 2*q+(h+2-2)/2  # path of h+2 edges, including the comparison tail
assert s.simplify(path_R-((h+2)/2+s.sqrt(2)-1)) == 0
print("bridge correction = (y-x)*(1/sqrt(2)-z); augmented path R =",path_R)

# Additional safe pruning: sum the exact R(G)-R(G-e) over all core
# edges. All those deletions preserve connectivity. Group terms by vertex.
a,c,U,V = s.symbols("a c U V", real=True)
# c = core degree, U = sum of incident core weights, V = sum of tail weights,
# a = sqrt(d/(d-1))-1. Each core weight occurs in c-1 neighbour updates.
P = (s.Rational(1,2)-a*(c-1))*U-a*c*V
assert s.expand(P-(U/2-a*(c*(U+V)-U))) == 0
print("vertex contribution to sum of deletion gains:",P)
for t in range(3):
    vals = []
    for d in range(2+t,8):
        C = d-t
        A = s.sqrt(s.Rational(d,d-1))-1
        coeff = s.Rational(1,2)-A*(C-1)
        assert coeff.is_positive
        # Core neighbours have degree <= 7, tail neighbours have degree >= 1.
        p = coeff*C/s.sqrt(7*d)-A*C*t/s.sqrt(d)
        bound = s.Rational(1,60) if t==0 else -s.Rational(t,6)
        assert s.simplify(p-bound).is_positive
        vals.append((d, p))
    d,p = min(vals, key=lambda v: v[1].evalf())
    print("tails at vertex =",t,"worst lower bound at degree",d,":",s.simplify(p))

# If no core deletion lowers R, there are at most 20 nonbase vertices
# and at most 2 bases. Bound S separately on core edges and each tail.
Q = 1-2*s.sqrt(14)/9
for d,e in product(range(2,8),repeat=2):
    ratio = 1-2*s.sqrt(d*e)/(d+e)
    assert s.simplify(Q-ratio).is_nonnegative
tail_bounds = []
for length in (1,2,3):
    for d in range(3,8):
        ds = [d]+[2]*(length-1)+[1]
        v = sum((1/s.sqrt(i)-1/s.sqrt(j))**2 for i,j in zip(ds,ds[1:]))
        assert s.simplify(s.Rational(2,5)-v).is_positive
        tail_bounds.append(v)
upper = 22*Q+s.Rational(4,5)
assert s.simplify(5-upper).is_positive
print("S upper bound when all deletion gains <= 0:",s.expand(upper),"< 5")
```
