```python
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd
from pysat.solvers import Minicard

@lru_cache(None)
def norm(t):
    g = gcd(*t)
    u = tuple(x // g for x in t)
    return min(u, tuple(u[-1] - x for x in reversed(u)))

def cls(t):
    return norm(tuple(x - t[0] for x in t))

# For {0,b,c,d}, the product-of-four-squares quotient is
# Y^2 = X(X+B)(X+C), B=b(d-c), C=c(d-b).
# The constant progression gives P=(bc,bcd). The quotient has full
# rational 2-torsion, so by Mazur its torsion exponent is at most 8.
@lru_cache(None)
def trivial_point_order(t):
    _, b, c, d = t
    B, C = b*(d-c), c*(d-b)
    P = (F(b*c), F(b*c*d))
    x, y = P
    for n in range(2, 9):
        if x == P[0] and y == -P[1]:
            return n
        if x == P[0]:
            m = (3*x*x + 2*(B+C)*x + B*C)/(2*y)
        else:
            m = (y-P[1])/(x-P[0])
        xx = m*m - (B+C) - x - P[0]
        x, y = xx, m*(x-xx)-y
    return 0  # P has infinite order, not a rank-zero quotient.

def rank_zero_possible(p):
    return any(trivial_point_order(cls(t)) for t in combinations(p, 4))

P = sorted({cls((0, *c)) for c in combinations(range(1, 19), 4)})
Z = {p for p in P if rank_zero_possible(p)}
print("Five-classes with at least one potentially rank-zero quartet quotient:",
      len(Z), "of", len(P), "; by span:", sorted(Counter(p[-1] for p in Z).items()),
      flush=True)

# Overestimate what rank-zero quartet classifications can exclude:
# ban every such five-class, even if the quartet actually has positive
# rank. Also ban EVERY five-class of span <=17 regardless of rank.
witness0 = [0,9,10,17,20,28,33,37,38,51,54,55,56]
def short(S):
    return Counter(q for t in combinations(S, 5) if (q := cls(t))[-1] <= 18)

with Minicard() as s:
    s.add_clause([1])
    s.add_atmost(list(range(-57, 0)), 44)
    for d in range(1, 19):
        for a in range(57-3*d):
            s.add_clause([-(1+a+j*d) for j in range(4)])
    for d in range(1, 15):
        for a in range(57-4*d):
            s.add_atmost(list(range(1+a, min(58, 2+a+17*d), d)), 4)
    for p in sorted(q for q in Z if q[-1] == 18):
        for u in {p, tuple(18-x for x in reversed(p))}:
            for d in (1, 2, 3):
                for a in range(57-18*d):
                    s.add_clause([-(1+a+d*x) for x in u])
    if not (short(witness0).keys() & Z):
        S = witness0
    elif s.solve():
        S = sorted(v-1 for v in s.get_model() if 1 <= v <= 57)[:13]
    else:
        S = None
    print("Avoiding all span <=17 and all possibly rank-zero short classes:", S)
    if S is not None:
        C = short(S)
        assert len(S) == 13 and all(p[-1] == 18 and p not in Z for p in C)
        assert all(not all(a+j*d in S for j in range(4))
                   for d in range(1, 19) for a in range(57-3*d))
        print("Remaining classes with multiplicities:", sorted(C.items()))
        print("All five quartet quotients have a certified infinite-order point "
              "in every remaining class. This does not rule out genus-five classifications.")
```
