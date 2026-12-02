```python
from collections import Counter
from math import comb
import sympy as sp

S, L = "100", "1000"
P = "".join({"S": S, "L": L}[z] for z in "SL"*2 + "LS"*2)
p = len(P)
rot = {P[i:] + P[:i] for i in range(p)}
assert len(rot) == p
D = 3*p

def root(b, k):
    bits = tuple(map(int, b))*k
    m = len(bits)
    return tuple(v for i, bit in enumerate(bits, 1) if (v := m-i+bit) > 0)

def walk_counts(lam):
    # At time t, a surviving original row of initial size v has size v+t.
    # Playing it sets the new length to v+t. Thus the next original
    # size w is legal iff w >= v-2; the first must be >= len(lam)-1.
    first = len(lam)-1
    lowest = first-2*(D-1)
    assert lowest > D+1   # newly created unit rows cannot become playable
    multiplicity = Counter(lam)
    tab = {(0, 0): [1]+[0]*D}
    for v in range(lam[0], lowest-1, -1):
        nxt = {}
        for (u2, u1), poly in tab.items():
            # Insert copies of the new smallest size v into the word of
            # larger sizes. Each allowed gap accepts an arbitrary run.
            slots = u2 + u1 + (v >= first)
            for j in range(1 + (multiplicity[v] if slots else 0)):
                ways = comb(slots+j-1, j) if j else 1
                dest = nxt.setdefault((u1, j), [0]*(D+1))
                for n, a in enumerate(poly[:D+1-j]):
                    dest[n+j] += ways*a
        tab = nxt
    return list(map(sum, zip(*tab.values())))

walks = list(map(sum, zip(*(walk_counts(root(b, D+2)) for b in sorted(rot)))))
# A reverse walk of length n corresponds to one endpoint of level <= n:
# its entire forward path, including any cycle steps, is unique.
a = [walks[n] - (walks[n-1] if n else 0) for n in range(D+1)]

# Independent low-level check using literal partitions, omitting cycle edges.
def parents(lam):
    ell = len(lam)
    for i, v in enumerate(lam):
        if v < ell-1:
            break
        if not i or v != lam[i-1]:
            yield tuple(z+1 for z in lam[:i]+lam[i+1:]) + (1,)*(v-ell+1)

cyc = {root(b, 8) for b in rot}
layer = cyc
direct = [len(layer)]
for _ in range(7):
    layer = {q for lam in layer for q in parents(lam) if q not in cyc}
    direct.append(len(layer))
assert direct == a[:len(direct)]

# Reconstruct without using the proposed Q, numerator, cuts, or block weights.
# Theorem 1.2 bounds the bidegree by (2p,p); agreement through x^(3p)
# proves equality by cross multiplication.
M = sp.Matrix([[a[n-j] for j in range(p+1)] for n in range(2*p+1, D+1)])
basis = M.nullspace()
q = next(v for v in basis if v[0])
q = list(q/q[0])
num = [sum(q[j]*a[n-j] for j in range(min(n,p)+1)) for n in range(D+1)]
assert not any(num[2*p+1:])
x = sp.symbols("x")
def as_poly(co):
    return sp.Poly.from_list(list(reversed(co)), gens=x, domain=sp.QQ)
N, Q = as_poly(num), as_poly(q)
g = N.gcd(Q)
N, Q = N.exquo(g), Q.exquo(g)
c = Q.nth(0)
N, Q = N.mul_ground(1/c), Q.mul_ground(1/c)
print("P, distinct rotations:", P, len(rot))
print("literal partition levels:", direct)
print("coefficients used, nullity:", len(a), len(basis))
print("degrees and gcd:", N.degree(), Q.degree(), N.gcd(Q).as_expr())
print("N ascending:", N.all_coeffs()[::-1])
print("Q factored:", sp.factor(Q.as_expr()))
print("Q ascending:", Q.all_coeffs()[::-1])
```
