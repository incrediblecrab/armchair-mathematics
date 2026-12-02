```python
from math import comb
from sympy import Poly, symbols

x = symbols("x")
def poly(f):
    return Poly(f, x, domain="ZZ")
zero, one, X = map(poly, (0, 1, x))

C, D = "WBB", "WWBB"
U, V = C + D, D + C
P = U + U + V + V
p = len(P)
bits = tuple(int(c == "B") for c in P)
rotations = {P[r:] + P[:r] for r in range(p)}
print("P, length, distinct rotations:", P, p, len(rotations))
assert len(rotations) == p == 28

dead, live = (0, 0), (1, 0)
def step(states, capacity, start_allowed=False):
    out = {}
    for (a, b), weight in states.items():
        slots = a + b + int(start_allowed)
        for j in range(capacity + 1):
            if j and not slots:
                continue
            ways = comb(slots + j - 1, j) if j else 1
            key = (b, j)
            out[key] = out.get(key, zero) + weight * (X**j) * ways
    return out

def passage(block):
    cyclic_next = block[1:] + "W"
    caps = [1 - int(a == "B") + int(b == "B")
            for a, b in zip(block, cyclic_next)]
    states = {live: one}
    for c in caps:
        states = step(states, c)
    assert set(states) == {dead, live}
    return caps, states[dead], states[live]

for block in (C, D):
    caps, E, T = passage(block)
    print("block, capacities, dead, live:", block, caps, E.as_expr(), T.as_expr())

_, EU, TU = passage(U)
_, EV, TV = passage(V)
assert TU == TV
T = TU
_, EP, TP = passage(P)
NF = EU + T**2 * EV
Q = (one - T) * (one + T**2)
assert EP == (one + T) * NF and one - TP == (one + T) * Q
print("T, degree of common denominator:", T.as_expr(), Q.degree())

# At root rotation r, process through the first cut at the start of
# this particular UUVV phase that is beyond the initial allowance.
A = B = zero
for r in range(p):
    def bit(i):
        return bits[(r + i - 1) % p]
    end = (-r) % p
    if end < 3:
        end += p
    states = {dead: one}
    for h in range(end + 1):
        cap = bit(1) if h == 0 else 1 - bit(h) + bit(h + 1)
        states = step(states, cap, h <= 2 - bit(p))
    assert set(states) == {dead, live}
    A += states[dead]
    B += states[live]

num = (one - X) * (A * Q + B * NF)
gcd = num.gcd(Q)
nr, dr = num.exquo(gcd), Q.exquo(gcd)
if dr.nth(0) == -1:
    nr, dr = -nr, -dr
assert dr.nth(0) == 1
print("gcd with Q:", gcd.as_expr())
print("reduced numerator coefficients, ascending:", nr.all_coeffs()[::-1])
print("reduced denominator coefficients, ascending:", dr.all_coeffs()[::-1])
print("reduced degrees (num, den):", nr.degree(), dr.degree())

# Independent check: enumerate ordinary partitions by first-hit level
# using only Definition 1.1, not the label-word transfer.
def finite_levels(k, depth):
    m = p * k
    front = set()
    for r in range(p):
        rows = [m-i+bits[(r+i-1) % p] for i in range(1, m+1)]
        front.add(tuple(v for v in rows if v))
    seen = set(front)
    counts = [len(front)]
    for _ in range(depth):
        nxt = set()
        for rows in front:
            ell = len(rows)
            for i, size in enumerate(rows):
                if size < ell-1:
                    break
                if i and size == rows[i-1]:
                    continue
                q = tuple(v+1 for v in rows[:i] + rows[i+1:]) + (1,)*(size-ell+1)
                if q not in seen:
                    nxt.add(q)
        seen.update(nxt)
        front = nxt
        counts.append(len(front))
    return counts

depth = 8
coeff = []
for n in range(depth+1):
    coeff.append(nr.nth(n) - sum(dr.nth(i)*coeff[n-i]
                                 for i in range(1, min(n, dr.degree())+1)))
print("H coefficients through depth 8:", coeff)
for k in (1, 2):
    counts = finite_levels(k, depth)
    print("direct finite levels, k =", k, ":", counts)
    assert counts == coeff
```
