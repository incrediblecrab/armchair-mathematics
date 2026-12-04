```python
from itertools import combinations
from collections import Counter
import sympy as s

E = tuple(range(8))
pairs = [frozenset((i,i+1)) for i in range(0,8,2)]
bad = {a|b for a,b in combinations(pairs,2)} - {pairs[2]|pairs[3]}
bases = [I for I in combinations(E,4) if frozenset(I) not in bad]
x = s.symbols('x1:9')
p = sum(s.prod(x[j] for j in I) for I in bases)
ones = dict.fromkeys(x,1)
point = {**ones, x[0]:-s.Rational(11,10)}

# Build a definite symmetric pencil for EVERY singleton contraction F_i.
# Its lower diagonal blocks D_G/(2c) correspond to squares c*l^2 below;
# connect each block's first entry to the common apex by the linear form l.
# D_G = [[S+y_G, y_rest^T],[y_rest,(S-y_G)I]].
# Its (0,0) inverse entry is (S-y_G)/(2Q), Q=e2(y).
sizes, values, min_slacks = [], [], []
for i in E:
    j = i^1
    rest = [k for k in E if k not in (i,j)]
    groups = []
    for a,b in combinations(rest,2):
        if frozenset((i,j,a,b)) in bad:
            groups.append((a,b))
    grouped = {k for g in groups for k in g}
    groups += [(k,) for k in rest if k not in grouped]
    y = [sum(x[k] for k in g) for g in groups]
    S = sum(y)
    Q = sum(a*b for a,b in combinations(y,2))
    apex = x[j]+S/3
    F = p.diff(x[i])
    numerator = apex*Q
    size = 1
    slacks = []
    for k,g in enumerate(groups):
        Y, h = y[k], S-y[k]
        other = s.Matrix(y[:k]+y[k+1:])
        D = s.Matrix.vstack(s.Matrix([[S+Y]]).row_join(other.T),
                            other.row_join(h*s.eye(len(other))))
        u = s.Matrix([h, *(-other)])
        assert (D*u-s.Matrix([2*Q]+[0]*len(other))).applyfunc(s.expand).is_zero_matrix
        squares = [(s.Rational(1,3),Y)] if len(g)==1 else [
            (s.Rational(1,12),Y), (s.Rational(1,4),x[g[0]]-x[g[1]])]
        for c,l in squares:
            numerator -= c*l*l*h
            size += D.rows
        for pt in (ones,point):
            # Lower block positive definite by its scalar Schur complement.
            assert h.subs(pt)>0 and Q.subs(pt)>0
        slacks.append(h.subs(point))
    assert s.expand(F-numerator)==0
    assert F.subs(ones)>0 and F.subs(point)>0
    sizes.append(size)
    values.append(F.subs(point))
    min_slacks.append(F.subs(point)/Q.subs(point))

print("singleton pencil sizes:",sizes,"total:",sum(sizes))
print("singleton cubic values at (-11/10,1,...,1):",values)
print("Schur complements there:",min_slacks)
print("parent quartic there:",p.subs(point),"and at ones:",p.subs(ones))
```
