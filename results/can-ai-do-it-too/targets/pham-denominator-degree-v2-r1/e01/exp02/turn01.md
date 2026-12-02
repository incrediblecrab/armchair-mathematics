```python
from collections import Counter
import sympy as sp

x = sp.symbols("x")
U, V = "WWBBBB", "WWWWBB"
blocks = (U, U, V, V)
P = "".join(blocks)
rotations = [P[i:] + P[:i] for i in range(len(P))]
assert len(set(rotations)) == len(P) == 24

def offsets(s):
    return tuple(i - int(b == "B") for i, b in enumerate(s, 1))

def words(bag, allowed):
    # Yield nonempty legal words and the unused multiset, counting equal rows once.
    for d in sorted(set(bag) & allowed):
        i = bag.index(d)
        rest = bag[:i] + bag[i+1:]
        yield (d,), rest
        for tail, unused in words(rest, {e for e in rest if e <= d + 2}):
            yield (d,) + tail, unused

def poly(counts):
    return sum((n*x**i for i, n in counts.items()), sp.S.Zero)

def transfer(bag, first, include_empty):
    a, y = Counter(), Counter()
    a[0] = int(include_empty)
    for w, rest in words(bag, first):
        a[len(w)] += 1
        if w[-1] == 5:
            # Crossing is 5 -> 7. After any nonempty excursion, every
            # unused old offset is reachable, but 5 is gone: no recrossing.
            y[len(w)] += 1
            for z, _ in words(rest, set(rest)):
                y[len(w) + len(z)] += 1
    return poly(a), poly(y)

A, Y, C, E = {}, {}, {}, {}
for s in (U, V):
    bag = offsets(s)
    A[s], Y[s] = transfer(bag, {1}, False)
    C[s] = E[s] = 0
    starts = []
    for j in range(6):
        # Both preceding blocks end in B. In untranslated coordinates
        # the initial cutoff is 2 - b_previous; exclude the cycle move.
        prev = "B" if j == 0 else s[j-1]
        cutoff = j + 2 - int(prev == "B")
        assert cutoff < 7
        first = {d for d in bag[j:] if d <= cutoff} - {bag[j]}
        starts.append(sorted(first))
        c, e = transfer(bag[j:], first, True)
        C[s] += c
        E[s] += e
    print(s, "offsets", bag, "first sets", starts)
    print("A =", A[s], "\nY =", Y[s], "\nC =", C[s], "\nE =", E[s])

assert Y[U] == Y[V]
y = Y[U]
D = sp.expand((1-y)*(1+y**2))
def exact_quot(a, b):
    return sp.Poly(a, x, domain=sp.ZZ).exquo(sp.Poly(b, x, domain=sp.ZZ)).as_expr()

# F_j = A_j + y F_(j+1). Compute D F_j by exact polynomial division.
DF = []
for j in range(4):
    raw = sum(y**i * A[blocks[(j+i) % 4]] for i in range(4))
    DF.append(exact_quot(raw, 1+y))
assert all(sp.expand(DF[j] - D*A[blocks[j]] - y*DF[(j+1) % 4]) == 0
           for j in range(4))
N = sp.expand(sum(C[s]*D + E[s]*DF[(j+1) % 4] for j, s in enumerate(blocks)))
g = sp.gcd(N, D)
print("D = (1-Y)(1+Y^2); degree", sp.degree(D, x))
print("N = D H, coefficients low-to-high:", sp.Poly(N, x).all_coeffs()[::-1])
print("gcd(N,D) =", sp.factor(g), "; reduced denominator degree =", sp.degree(D, x)-sp.degree(g, x))

# Independent check using actual integer partitions and the reversed beta rule.
q = 2*len(P)
roots = set()
for s in rotations:
    rows = tuple(q-i+int(b == "B") for i, b in enumerate(s*2, 1))
    roots.add(tuple(t for t in rows if t))
layer = roots
levels = [len(layer)]
for depth in range(9):
    nxt = set()
    for rows in layer:
        L = len(rows)
        for i, t in enumerate(rows):
            if t < L-1:
                break
            if i and rows[i-1] == t:
                continue
            child = tuple(a+1 for a in rows[:i]+rows[i+1:]) + (1,)*(t-L+1)
            if child not in roots:
                assert child not in nxt
                nxt.add(child)
    layer = nxt
    levels.append(len(layer))
for i in range(len(levels)):
    assert sum(D.coeff(x, j)*levels[i-j] for j in range(i+1)) == N.coeff(x, i)
print("Direct partition levels for k=2, depths 0..9:", levels)
```
