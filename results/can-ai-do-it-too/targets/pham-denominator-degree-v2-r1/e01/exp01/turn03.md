```python
from collections import Counter
import sympy as s

P = "WWBBBWWWBB"
b = tuple(int(c == "B") for c in P)
x = s.symbols("x")
assert len({P[j:] + P[:j] for j in range(10)}) == 10

# Enumerate distinct legal words on one block or block suffix.
# For words containing 4, a nonempty fresh-block path can be inserted
# immediately after 4: the only upward crossing is 4 -> 6.
def local(rows, first):
    total, gate = Counter(), Counter()
    def visit(rem, word):
        total[len(word)] += 1
        if 4 in word:
            gate[len(word)] += 1
        for v in set(rem):
            if (v not in first) if not word else (v > word[-1] + 2):
                continue
            i = rem.index(v)
            visit(rem[:i] + rem[i+1:], word + (v,))
    visit(rows, ())
    return tuple(sum(c*x**n for n, c in a.items()) for a in (total, gate))

fresh, rotations = [], []
for k in (0, 5):
    rows = tuple(i+1-b[k+i] for i in range(5))
    assert min(rows) == 1 and max(rows) == 4 and rows.count(4) == 1
    a, y = local(rows, {1})
    fresh.append((a-1, y))
    for j in range(5):
        threshold = j+2-b[(k+j-1) % 10]
        assert threshold < 6
        first = {v for v in rows[j:] if v <= threshold} - {rows[j]}
        c, e = local(rows[j:], first)
        rotations.append((k//5, c, e))
    print("offsets, A, Y:", rows, a-1, y)

# Solve the alternating-block equations without assuming state equivalence.
(a, y), (d, z) = fresh
F = (s.cancel((a+y*d)/(1-y*z)), s.cancel((d+z*a)/(1-z*y)))
assert s.cancel(F[0]-F[1]) == 0
C = sum(c for _, c, e in rotations)
E = sum(e for _, c, e in rotations)
H = s.cancel(sum(c+e*F[1-i] for i, c, e in rotations))
N, Q = s.fraction(H)
q0 = Q.subs(x, 0)
N, Q = s.expand(N/q0), s.expand(Q/q0)
print("C, E:", C, E)
print("normalized N, Q:", N, Q)
print("gcd and reduced denominator degree:", s.gcd(N, Q), s.degree(Q, x))
```
