```python
from collections import Counter
from math import comb
import sympy as sp

x = sp.symbols("x")
U, V = "BWW", "BBWW"
A, C = U + V, V + U
P = A + A + C + C
p, k, D = len(P), 86, 84
n = p * k
rotations = [P[r:] + P[:r] for r in range(p)]
assert p == len(set(rotations)) == 28
print("P:", P, "distinct rotations:", len(set(rotations)))

# State (a,b,d): copies used at heights h+2 and h+1, and word length.
def insert_height(states, multiplicity, start_allowed, limit):
    out = Counter()
    for (a, b, d), count in states.items():
        slots = a + b + int(start_allowed)
        out[b, 0, d] += count
        if slots:
            for t in range(1, min(multiplicity, limit - d) + 1):
                out[b, t, d+t] += count * comb(slots+t-1, t)
    return out

def stop_return(block):
    bits = [0] + [int(c == "B") for c in block]
    mult = [1-a+b for a, b in zip(bits, bits[1:])]
    states = {(0, 1, 0): 1}
    for m in mult:
        states = insert_height(states, m, False, len(block))
    E, F = (sp.expand(sum(count*x**d for (_, b, d), count in states.items()
                          if b == use)) for use in (0, 1))
    print(block, "multiplicities:", mult, "stop:", E, "return:", F)
    return E, F

EU, u = stop_return(U)
EV, v = stop_return(V)
assert (EU, u) == (1+x+x**2, x**2+2*x**3)
assert (EV, v) == (1+2*x+3*x**2+3*x**3, x**2+2*x**3+3*x**4)

# Direct partition reverse moves, independent low-depth check.
def direct_counts(rows, depth, counts):
    counts[depth] += 1
    if depth == len(counts)-1:
        return
    ell = len(rows)
    for i, s in enumerate(rows):
        if s < ell-1:
            break
        if i and s == rows[i-1]:
            continue
        child = tuple(t+1 for t in rows[:i] + rows[i+1:]) + (1,)*(s-ell+1)
        direct_counts(child, depth+1, counts)

# Full finite-root calculation does not use U,V or the return weights.
G = [0]*(D+1)
direct = [0]*5
for rotation in rotations:
    rows = tuple(h for i, c in enumerate(rotation*k, 1)
                 if (h := n-i+int(c == "B")) > 0)
    direct_counts(rows, 0, direct)
    mult = Counter(rows)
    states = {(0, 0, 0): 1}
    # First original height >= n-2; each subsequent drop is at most 2.
    for h in range(n, n-2*D-1, -1):
        states = insert_height(states, mult[h], h >= len(rows)-1, D)
    for (_, _, d), count in states.items():
        G[d] += count

assert direct == G[:len(direct)]
H = [G[0]] + [G[d]-G[d-1] for d in range(1, D+1)]
f = u*v
Q = sp.Poly((1-f)*(1+f**2), x, domain=sp.ZZ)
q = [int(Q.nth(i)) for i in range(Q.degree()+1)]
product = [sum(q[i]*H[d-i] for i in range(min(d, Q.degree())+1))
           for d in range(D+1)]
N = sp.Poly.from_list(product[:57][::-1], x, domain=sp.ZZ)
gcd = sp.gcd(N, Q)
print("Direct cumulative counts, depths 0..4:", direct)
print("H[0..8]:", H[:9], "H[84]:", H[84])
print("Q coefficients, ascending:", q)
print("N coefficients, ascending:", [int(N.nth(i)) for i in range(N.degree()+1)])
print("QH coefficients at degrees 57..84:", product[57:])
print("deg N:", N.degree(), "deg Q:", Q.degree(), "gcd(N,Q):", gcd.as_expr())
assert product[57:] == [0]*28
print("Reduced denominator degree:", Q.exquo(gcd).degree())
```
