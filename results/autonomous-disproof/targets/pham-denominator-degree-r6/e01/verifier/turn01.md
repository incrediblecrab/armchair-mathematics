```python
from collections import Counter, defaultdict
from math import comb
import sympy as sp

blocks = {"U": "100", "V": "1100"}
P = "".join(blocks[c] for c in "UVUVVUVU")
rotations = [P[i:] + P[:i] for i in range(len(P))]
assert len(P) == len(set(rotations)) == 28
J = 84

def root(r, k):
    bits = r * k
    n = len(bits)
    return tuple(h for i, b in enumerate(bits, 1)
                 if (h := n - i + int(b)) > 0)

def beta(rows):
    return tuple(sorted([len(rows)] + [h-1 for h in rows if h > 1],
                        reverse=True))

C = [0] * (J+1)
for r in rotations:
    rows = root(r, 86)
    n = len(r) * 86
    assert beta(rows) == root(r[-1] + r[:-1], 86)
    m = Counter(rows)
    dp = {(0, 0, 0): 1}
    for h in range(n, n-2*J-1, -1):
        nxt = defaultdict(int)
        for (a, b, j), count in dp.items():
            # A run of h can start the word if initially legal, or
            # follow h+1 or h+2. Equal-height rows are indistinguishable.
            s = a + b + int(h >= len(rows)-1)
            nxt[b, 0, j] += count
            if s:
                for t in range(1, min(m[h], J-j)+1):
                    nxt[b, t, j+t] += count * comb(s+t-1, t)
        dp = nxt
    for (_, _, j), count in dp.items():
        C[j] += count

H = [C[0]] + [C[j]-C[j-1] for j in range(1, J+1)]

# Independent shallow check: breadth-first search of actual partitions,
# skipping states already seen, so it counts first arrival at the cycle.
front = {root(r, 2) for r in rotations}
seen = set(front)
for j in range(8):
    assert len(front) == H[j]
    if j == 7:
        break
    following = set()
    for rows in front:
        for i, h in enumerate(rows):
            if h < len(rows)-1:
                break
            if i and rows[i-1] == h:
                continue
            prev = (tuple(v+1 for v in rows[:i] + rows[i+1:])
                    + (1,) * (h-len(rows)+1))
            assert beta(prev) == rows
            following.add(prev)
    front = following - seen
    seen.update(front)

# Reconstruct with Theorem 1.2's bounds only, without prescribing Q or N.
A = sp.Matrix([[H[j-i] for i in range(29)] for j in range(57, J+1)])
basis = A.to_DM().nullspace().to_Matrix().tolist()
v = next(v for v in basis if v[0] != 0)
v = [sp.Rational(c, v[0]) for c in v]
u = [sum(v[i]*H[j-i] for i in range(min(j, 28)+1)) for j in range(J+1)]
assert not any(u[57:])

x = sp.symbols("x")
def poly(coeffs):
    return sp.Poly.from_list(list(reversed(coeffs)), x, domain=sp.QQ)

N, Q = poly(u), poly(v)
g = N.gcd(Q)
N, Q = N.exquo(g), Q.exquo(g)
scale = 1/Q.nth(0)
N, Q = N.mul_ground(scale), Q.mul_ground(scale)
resid = [sum(Q.nth(i)*H[j-i] for i in range(min(j, Q.degree())+1))
         - N.nth(j) for j in range(J+1)]
assert not any(resid)

f = (x**2+2*x**3)*(x**2+2*x**3+3*x**4)
print("P:", P, "rotations:", len(set(rotations)))
print("levels 0..8:", H[:9], "level 84:", H[-1])
print("N ascending:", [N.nth(i) for i in range(N.degree()+1)])
print("Q equals (1-f)(1+f^2):", Q == sp.Poly((1-f)*(1+f**2), x, domain=sp.QQ))
print("degrees:", N.degree(), Q.degree(), "gcd:", N.gcd(Q).as_expr())
print("zero residual coefficients:", resid.count(0))
```
