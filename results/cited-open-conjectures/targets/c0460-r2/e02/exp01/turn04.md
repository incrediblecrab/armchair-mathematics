```python
from fractions import Fraction as F
from functools import cache
from math import isqrt

# Strengthen the existing leaf screen using simplicity of the direct
# corridors. In their graph J, a component C contributes |C|-1 to
# forest rank, at least sum_{v in C} deg_J(v)/(d_v+1).
# Extend a maximal forest of J to a core spanning tree. Every omitted
# nondirect corridor supplies an interior leaf. Thus the leaf lower
# bound is max(D, k - sum_direct a(d,e)), with a defined below.
Q = 10**12

@cache
def rootfloor(d):
    return isqrt(Q*Q//d)

@cache
def w(d):
    return 1-F(2, d)

@cache
def a(d, e):
    return 1-F(1, d+1)-F(1, e+1)

@cache
def x2up(d):
    return F((rootfloor(2)+1-rootfloor(d))**2, Q*Q)

@cache
def diff2up(d, e):
    assert d <= e
    return F((rootfloor(d)+1-rootfloor(e))**2, Q*Q) if d < e else F(0)

@cache
def budget(D):
    # A vertex of degree d supplies d*w(d)=d-2 budget units.
    # A nondirect corridor costs x_d^2+x_e^2 in defect S.
    # A direct corridor costs (x_d-x_e)^2 + t*a(d,e) in the
    # augmented defect. Choose t so BOTH costs fit their stub budgets.
    alpha = max(x2up(d)/w(d) for d in range(3, D+1))
    t, tight = min(((alpha*(w(d)+w(e))-diff2up(d,e))/a(d,e), (d,e))
                   for e in range(3,D+1) for d in range(3,e+1))
    assert t >= 0
    return alpha, min(t, F(1)), tight

def gap_bound(k, D):
    # S <= sum d*x_d^2 < sum (d-2)/2 = k-1.
    if D >= k-1:
        return F(k-1-D)
    alpha, t, _ = budget(D)
    # S + t*sum_direct a <= alpha*(2k-2), while the leaf bound is
    # at least (1-t)*D + t*(k-sum_direct a).
    return min(alpha*(2*k-2)-D, alpha*(2*k-2)-(1-t)*D-t*k)

def up6(q):
    return F(-((-q.numerator*10**6)//q.denominator),10**6)

for k in range(2,101):
    scores = [(gap_bound(k,D),D) for D in range(3,2*k+1)]
    misses = [D for g,D in scores if g>0]
    if misses:
        print("first incomplete rank", k, "unexcluded maximum degrees", misses)
        break
    if k in (24,32,33,40,45,48,50) or k%10==0:
        g,D = max(scores)
        print("rank", k, "certified upper bound on S-leaves", up6(g),
              "at D", D)
    complete = k
print("complete leafless rank interval 2 through", complete)
print("rank-33 relaxed profile, D=5: S-leaves <=", up6(gap_bound(33,5)))
```
