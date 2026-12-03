```python
from collections import defaultdict, deque
from itertools import product
from math import lcm
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

q = sp.symbols("q")
fields = (3, 5, 7, 9, 11, 13, 17, 19, 23)
I = np.eye(4, dtype=np.int64)
A = np.array([[2,-1,0,0], [-1,2,-1,0], [0,-2,2,-1], [0,0,-1,2]])
gens = []
for i in range(4):
    s = I.copy()
    s[i] -= A[i]
    gens.append(s)

W = {I.tobytes(): I}
queue = deque([I])
while queue:
    w = queue.popleft()
    for s in gens:
        v = s @ w
        if v.tobytes() not in W:
            W[v.tobytes()] = v
            queue.append(v)
assert len(W) == 1152

short = {tuple(w[:, 2]) for w in W.values()}
long = {tuple(w[:, 0]) for w in W.values()}
roots = np.array(sorted(short | long))
b4 = [np.array(x) for x in product(range(2), repeat=4)
      if np.count_nonzero((roots @ x) % 2) == 16]
assert len(b4) == 3 and all(not np.any((np.array(sorted(long)) @ x) % 2) for x in b4)

def pair(a):
    t = tuple(map(int, a))
    return max(t, tuple(-x for x in t))

# On X/<S>, the cokernel size of qw-I is the product of its
# torsion cokernel size and the absolute determinant on the free quotient.
# The former depends only on q modulo the torsion exponent.
terms = defaultdict(list)
todo = set(W)
period = 1
rows = []
while todo:
    key = min(todo)
    w = W[key]
    todo.remove(key)
    queue = deque([w])
    size = 1
    while queue:
        v = queue.popleft()
        for s in gens:
            x = s @ v @ s
            k = x.tobytes()
            if k in todo:
                todo.remove(k)
                size += 1
                queue.append(x)
    if any(not np.any((w.T @ x - x) % 2) for x in b4):
        continue
    unused = {pair(a) for a in short}
    orbits = []
    while unused:
        a = min(unused)
        orb = []
        while a in unused:
            orb.append(a)
            unused.remove(a)
            a = pair(w @ a)
        orbits.append(orb)
    M = sp.Matrix(w.tolist())
    torus = M.charpoly(q).as_expr()
    counts = dict.fromkeys(fields, sp.S.Zero)
    for mask in range(1 << len(orbits)):
        S = [a for i, orb in enumerate(orbits) if (mask >> i) & 1 for a in orb]
        C = sp.Matrix(S).T if S else sp.zeros(4, 0)
        diag = smith_normal_form(C, domain=sp.ZZ)
        divisors = [abs(int(diag[i,i])) for i in range(min(diag.shape)) if diag[i,i]]
        rank = len(divisors)
        exponent = max(divisors, default=1)
        period = lcm(period, exponent)
        P = sp.Matrix.hstack(*C.row_join(sp.eye(4)).columnspace())
        action = P.inv() * M * P
        assert action[rank:, :rank] == sp.zeros(4-rank, rank)
        free = action[rank:, rank:].charpoly(q).as_expr() if rank < 4 else sp.S.One
        for residue in {f % exponent for f in fields}:
            k = 2 + (residue-2) % exponent
            index = hermite_normal_form((k*M-sp.eye(4)).row_join(C)).det()
            torsion = sp.cancel(index / free.subs(q, k))
            assert torsion.is_Integer and 1 <= torsion <= sp.prod(divisors)
            for f in fields:
                if f % exponent == residue:
                    counts[f] += (-1)**mask.bit_count() * torsion * free
    for f in fields:
        terms[f].append(size * counts[f] / (1152 * torus))
    rows.append((size, sp.factor(torus), sp.factor(counts[3])))

print("torsion period:", period)
print("class size | torus order | good-element count (q congruent to 3 modulo period)")
for row in sorted(rows, key=str):
    print(*row, sep=" | ")
formulas = {f: sp.factor(sum(terms[f])) for f in fields}
for formula in dict.fromkeys(formulas.values()):
    print("fields:", [f for f in fields if formulas[f] == formula])
    print("certified mass:", formula)
    print("gap from 1/3:", sp.factor(sp.Rational(1,3) - formula))
    num, den = sp.cancel(sp.diff(formula, q)).as_numer_denom()
    print("derivative numerator/denominator positive by shifting q=3+x:",
          all(min(sp.Poly(p.subs(q,q+3), q).all_coeffs()) >= 0
              and p.subs(q,3) > 0 for p in (num, den)))
assert formulas[3].subs(q, 3) == sp.Rational(179334, 604513)
assert all(formulas[f].subs(q, f) > sp.Rational(89, 325) for f in fields)
```
