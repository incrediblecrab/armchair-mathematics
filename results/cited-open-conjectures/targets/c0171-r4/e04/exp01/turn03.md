```python
import sympy as s
from itertools import combinations_with_replacement

# Bound S directly by the sum of the core-edge deletion gains, without
# an order cutoff. U,V are the sums of incident core and tail weights.
d,t,a,U,V = s.symbols("d t a U V")
c = d-t
alpha = s.Rational(1,2)-(d-1)*a
P = (s.Rational(1,2)-(c-1)*a)*U-a*c*V
assert s.expand(P-(alpha*U-a*(c*V-t*U))) == 0

def A(d):
    return s.sqrt(s.Rational(d,d-1))-1

def alpha(d):
    return s.Rational(1,2)-(d-1)*A(d)

# For each core edge, its squared difference is no more than four times
# the contribution of that edge to sum_v alpha(d_v)*U_v.
slacks = {}
for d,e in combinations_with_replacement(range(2,8),2):
    ratio = (d+e)/s.sqrt(d*e)-2
    slack = s.simplify(4*(alpha(d)+alpha(e))-ratio)
    assert slack.is_positive
    slacks[d,e] = slack
worst = (2,7)
assert all(s.simplify(x-slacks[worst]).is_nonnegative for x in slacks.values())
print("core degree pairs:",len(slacks),"minimum exact slack:",worst,slacks[worst])

# At a base, c*V-t*U <= c*t*(1-1/sqrt(7))/sqrt(d).
# On a tail, reciprocal square roots of degrees increase from 1/sqrt(d)
# to 1, so the sum of squared increments is largest for a direct leaf.
F = {}
for d in range(3,8):
    F[d] = s.simplify((1-1/s.sqrt(d))**2 +
                      4*A(d)*(d-1)*(1-1/s.sqrt(7))/s.sqrt(d))
    for t in (1,2):
        c = d-t
        if c < 2:
            continue
        for length in (1,2,3):
            ds = [d]+[2]*(length-1)+[1]
            S_tail = sum((1/s.sqrt(i)-1/s.sqrt(j))**2 for i,j in zip(ds,ds[1:]))
            local = S_tail + 4*A(d)*c*(1/s.sqrt(ds[1])-1/s.sqrt(7))/s.sqrt(d)
            assert s.simplify(F[d]-local).is_nonnegative
assert all(s.simplify(F[7]-x).is_nonnegative for x in F.values())
assert s.simplify(s.Rational(17,20)-F[7]).is_positive
print("largest per-tail allowance:", F[7], "< 17/20, at degree 7")
print("Thus S - 4*sum_core_e(R(G)-R(G-e)) <= t*F[7].")
print("For at most two tails and no improving deletion: S <=",s.expand(2*F[7]),"< 17/10.")
```
