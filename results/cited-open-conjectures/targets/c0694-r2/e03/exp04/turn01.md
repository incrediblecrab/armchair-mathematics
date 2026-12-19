```python
import itertools
import math
import random
from collections import Counter
import numpy as np

F = np.arange(25)
x, y = F[:, None], F[None, :]
A = (x % 5 + y % 5) % 5 + 5 * ((x // 5 + y // 5) % 5)
U = (x % 5 * (y % 5) + 2 * (x // 5) * (y // 5)) % 5 + 5 * (
    (x % 5 * (y // 5) + x // 5 * (y % 5)) % 5
)
P = [np.ones(25, dtype=int)]
for _ in range(24):
    P.append(U[P[-1], F])

# Average a hypothetical solution modulo 3. Use input translations,
# (input,output) scalings (z,z) and (1,z^2), and simultaneous Frobenius.
# Their group has order 25*32*2 = 1600, a unit modulo 3.
v = np.arange(25**3)
i, j, k = v % 25, v // 25 % 25, v // 625
def enc(a, b, c):
    return a + 25*b + 625*c

gens = []
for b in (1, 5):
    gens.append(enc(i, A[j, U[U[2,b],i]],
                    A[k, A[U[U[3,b],j], U[U[3,U[b,b]],i]]]))
for a, c in ((5, 5), (1, 2)):
    gens.append(enc(*(U[U[c,P[e][a]],m] for e,m in enumerate((i,j,k),1))))
gens.append(enc(P[5][i], P[5][j], P[5][k]))

orb = np.full(len(v), -1, dtype=int)
norb = 0
for start in range(len(v)):
    if orb[start] != -1:
        continue
    orb[start] = norb
    todo = [start]
    while todo:
        s = todo.pop()
        for f in gens:
            t = f[s]
            if orb[t] == -1:
                orb[t] = norb
                todo.append(t)
    norb += 1
print("moment orbits:", norb, "size histogram:", dict(Counter(np.bincount(orb))))

L, R = np.triu_indices(25, 1)
sw = np.tile(F, (len(L), 1))
sw[np.arange(300), L], sw[np.arange(300), R] = R, L
powers = np.array(P[1:4])[:, None, :]

def row(g):
    assert g[0] == 0 and len(set(g)) == 25 and np.sum(g[L] > g[R]) % 2 == 1
    # Compute M_j(tg) directly: t swaps inputs before applying g.
    terms = U[powers, g[sw][None, :, :]]
    moments = (terms % 5).sum(axis=2) % 5 + 5*((terms // 5).sum(axis=2) % 5)
    ids = enc(*moments)
    assert len(set(ids)) == 300
    return np.bincount(orb[ids], minlength=norb)

def permutations():
    base = U[5, F]
    yield ("zx",), base
    for e in range(1, 24):
        if math.gcd(e, 24) == 1:
            for c in range(1, 25):
                g = U[c, P[e]]
                if np.sum(g[L] > g[R]) % 2:
                    yield ("cx^e", c, e), g
    for a, b in itertools.combinations(range(2, 25), 2):
        g = base.copy()
        g[[1,a,b]] = base[[a,b,1]]
        yield ("(1 a b) then zx", a, b), g
    rng = random.Random(25)
    for idx in range(500):
        p = list(range(1,25))
        rng.shuffle(p)
        g = np.array([0] + p)
        if np.sum(g[L] > g[R]) % 2 == 0:
            g[[1,2]] = g[[2,1]]
        yield ("seed25", idx), g

basis, labels, rows = {}, [], []
for label, g in permutations():
    h = len(rows)
    labels.append(label)
    rows.append(row(g))
    w = rows[-1] % 3
    coeff = {h: 1}
    while np.any(w):
        p = int(np.flatnonzero(w)[0])
        a = int(w[p])
        if p not in basis:
            basis[p] = ((a*w) % 3, {s: a*t % 3 for s,t in coeff.items()})
            break
        u, proof = basis[p]
        w = (w-a*u) % 3
        for s,t in proof.items():
            coeff[s] = (coeff.get(s,0)-a*t) % 3
            if not coeff[s]:
                del coeff[s]
    else:
        rhs = sum(coeff.values()) % 3
        if not rhs:
            continue
        coeff = {s: rhs*t % 3 for s,t in coeff.items()}
        totals = sum(t*rows[s] for s,t in coeff.items())
        assert np.all(totals % 3 == 0) and sum(coeff.values()) % 3 == 1
        print("INCONSISTENT: rows examined, rank, certificate support:",
              len(rows), len(basis), len(coeff))
        print("certificate (row, multiplier):", [(labels[s],coeff[s]) for s in sorted(coeff)])
        print("weighted column sums:", totals.tolist())
        print("weighted RHS:", sum(coeff.values()), "=> 0 = 1 mod 3")
        break
else:
    print("No modular contradiction; rows examined:", len(rows), "rank:", len(basis))
```
