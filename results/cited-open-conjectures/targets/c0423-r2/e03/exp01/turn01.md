```python
from collections import Counter
from itertools import product
from sympy import Matrix, eye, symbols

signs = tuple(product((-1, 1), repeat=3))
basis = ((1, 0, 0), (0, 1, 0), (0, 0, 1))

def numerator(e, v):
    d = sum(a*b for a, b in zip(e, v))
    cross = tuple(e[(i+1)%3]*v[(i+2)%3] - e[(i+2)%3]*v[(i+1)%3]
                  for i in range(3))
    return tuple(v[i] + 2*e[i]*d + 4*cross[i] for i in range(3))

X = symbols("X")
for e in signs:
    A = Matrix.hstack(*(Matrix(numerator(e, v)) for v in basis))
    assert A.T*A == 49*eye(3) and A*Matrix(e) == 7*Matrix(e)
    assert A.charpoly(X).as_expr().expand() == ((X-7)*(X**2-2*X+49)).expand()
print("All 8 numerator matrices: A^T A = 49I, Ae = 7e, charpoly = (X-7)(X^2-2X+49)")

squares7 = {i*i % 7 for i in range(1, 7)}
counts7 = Counter()
for v in product(range(7), repeat=3):
    t = sum(a*a for a in v) % 7
    if -t % 7 in squares7:
        k = sum(all(a % 7 == 0 for a in numerator(e, v)) for e in signs)
        counts7[t, k] += 1
print("mod 7 (norm residue, number of integral choices): vector count =", sorted(counts7.items()))
assert all(k == 2 for t, k in counts7)

sphere5 = {v for v in product(range(5), repeat=3) if sum(a*a for a in v) % 5 == 2}
bad5 = {v for v in sphere5 if 0 not in v}
assert bad5 == {tuple(2*a % 5 for a in b) for b in signs}
counts5 = Counter()
for b in signs:
    v = tuple(2*a % 5 for a in b)
    for e in signs:
        image = tuple(pow(7, -1, 5)*a % 5 for a in numerator(e, v))
        aligned = e == b or e == tuple(-a for a in b)
        counts5[aligned, image.count(0), image == v] += 1
print("mod 5: norm-2 vectors =", len(sphere5), "; without a zero =", len(bad5))
print("mod 5 (e = ±b, zero coordinates in image, image fixes v): pair count =", sorted(counts5.items()))
assert counts5 == {(True, 0, True): 16, (False, 1, False): 48}

covered = [n for n in range(7) if -(20*n+2) % 7 in squares7]
print("n mod 7 covered:", covered, "; remaining:", sorted(set(range(7)) - set(covered)))
```
