```python
from collections import Counter, defaultdict
from itertools import combinations, permutations
from sympy import primerange

# A characteristic-two minor built directly from the actual chords, without
# using the normalized radius sets or the sparse-remainder formulas.
p = 79
I = {i*i % p for i in range(p)}

def raw_row(c):
    row = [0, 0, 0]
    for h in (c, -c):
        for r in range(1, (p+1)//2):
            if (h+r) % p not in I or (h-r) % p not in I:
                continue
            for j, k in enumerate((2, 3, 4)):
                for s in (-1, 1):
                    for t in range(k):
                        row[j] ^= 1 << ((s*k*h + (k-1-2*t)*r) % p)
    return row

def mul(a, b):
    out = 0
    while a:
        low = a & -a
        j = low.bit_length()-1
        out ^= ((b << j) & ((1 << p)-1)) | (b >> (p-j))
        a ^= low
    return out

rows = {c: raw_row(c) for c in range(1, (p+1)//2)}
for centers in combinations(rows, 3):
    det = 0
    for i, j, k in permutations(range(3)):
        det ^= mul(rows[centers[0]][i], mul(rows[centers[1]][j], rows[centers[2]][k]))
    # Canonical representative in F_2[X]/Phi_p, degree < p-1.
    if det >> (p-1):
        det ^= (1 << p)-1
    if det:
        print("p=79; paired centers, nonzero reduced determinant (bit j = coeff X^j):",
              centers, hex(det))
        break
else:
    raise AssertionError("no nonzero minor")

# Concrete projection from the paper's definition for lambda=mu=1.
# theta=2*pi/p; u=(0,-z_2,sin(2*theta)), so vertices 0 and 2 collide.
# E_j=X^j+X^-j. Expand 4<u,P_i> by product-to-sum in Z[X]/(X^p-1).
# All vectors have augmentation 0; two give the same real value iff equal:
# a difference vanishing at zeta must be an integer multiple of Phi_p,
# and the augmentation of Phi_p is p.
def level(i, p):
    v = Counter()
    for k in (2, 3, 4):
        for j, sign in ((2-k*i, 1), (2+k*i, -1), (2*k-i, -1), (2*k+i, 1)):
            v[j % p] += sign
            v[-j % p] += sign
    assert sum(v.values()) == 0
    return tuple(sorted((j, a) for j, a in v.items() if a))

losses = Counter()
exceptions = []
for p in primerange(79, 4944):
    if p % 16 != 15:
        continue
    I = sorted({i*i % p for i in range((p+1)//2)})
    fibers = defaultdict(list)
    for i in I:
        fibers[level(i, p)].append(i)
    loss = len(I)-len(fibers)
    losses[loss] += 1
    if p == 79 or loss != 1:
        collisions = [v for v in fibers.values() if len(v) > 1]
        if p == 79:
            print("p=79; N, m_S(u), all nonsingleton fibers:", len(I), len(fibers), collisions)
        else:
            exceptions.append((p, len(fibers), collisions))
print("lambda=mu=1, fixed normal formula; loss -> number of primes:", sorted(losses.items()))
print("exceptions after p=79:", exceptions)
```
