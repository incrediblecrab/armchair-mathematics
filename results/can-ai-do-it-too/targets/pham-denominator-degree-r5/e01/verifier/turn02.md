```python
from collections import Counter
from math import comb
import sympy as sp

# Compute the entire series by a periodic transfer, independently of the
# 30 coefficients, the proposed denominator, and the degree bounds.
P = tuple(map(int, "0001001011"))
p, m = len(P), 70
bits = P * (m // p)
root = tuple(r for i, b in enumerate(bits, 1) if (r := m-i+b) > 0)

def beta(q):
    return tuple(sorted([len(q)] + [r-1 for r in q if r > 1], reverse=True))

roots = []
q = root
while q not in roots:
    roots.append(q)
    q = beta(q)
assert q == root and len(roots) == p
x = sp.symbols("x")

def transfer(copies, labels, first_cap, start):
    # Entry (u,v,d): words of length d using processed labels, with
    # u,v occurrences of the last two processed labels.
    table = Counter({(*start, 0): 1})
    for h in labels:
        nxt = Counter()
        for (u, v, d), n in table.items():
            slots = u + v + int(h <= first_cap)
            for j in range(1 + (copies[h] if slots else 0)):
                ways = comb(slots+j-1, j) if j else 1
                nxt[v, j, d+j] += n * ways
        table = nxt
    assert all(v == 0 and u in (0, 1) for u, v, d in table)
    return tuple(sum(n*x**d for (u,v,d), n in table.items() if u == t)
                 for t in (0, 1))

dead0 = live0 = 0
blocks = set()
for q in roots:
    c = Counter(m-r for r in q)
    # Cut just after the BB -> W boundary: the last two multiplicities
    # are 1,0. Beyond the initial cap, (0,0) is permanently dead and
    # (1,0) is the only state from which more labels can be inserted.
    z = next(h for h in range(3, 3+p) if c[h-1] == 1 and c[h] == 0)
    dead, live = transfer(c, range(z+1), m-len(q)+1, (0, 0))
    dead0 += dead
    live0 += live
    assert all(c[h] == c[h+p] for h in range(z-1, z+p+1))
    blocks.add(transfer(c, range(z+1, z+p+1), -1, (1, 0)))

assert len(blocks) == 1
dead, live = blocks.pop()
assert live.subs(x, 0) == 0
# Every finite word is dead at some cut. From a live cut, its
# completion series F satisfies F = dead + live*F.
A = sp.cancel(dead0 + live0 * dead / (1-live))
H = sp.cancel((1-x)*A)
print("initial dead, live:", dead0, ";", live0)
print("one-period dead, live:", dead, ";", live)
print("1 - period live, factored:", sp.factor(1-live))
print("H:", H)
n, s = sp.fraction(H)
print("reduced degrees:", sp.degree(n, x), sp.degree(s, x))
print("absolute resultant:", abs(sp.resultant(n, s, x)))
```
