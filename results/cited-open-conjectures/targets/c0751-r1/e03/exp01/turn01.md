```python
from itertools import combinations
from collections import Counter

# Byte b represents sum_k bit_k(b)*t^k modulo t^8+t^4+t^3+t^2+1.
exp = [1]
for _ in range(255):
    x = exp[-1] << 1
    exp.append(x ^ 0x11d if x & 0x100 else x)
assert exp[-1] == 1 and len(set(exp[:-1])) == 255
log = {x: i for i, x in enumerate(exp[:-1])}
def mul(a, b):
    return exp[(log[a] + log[b]) % 255] if a and b else 0
def inv(a):
    return exp[-log[a] % 255]

Z = [exp[3*i] for i in range(85)]
assert len(set(Z)) == 85 and mul(Z[-1], Z[1]) == 1

orbits = []
seen = set()
for i in range(85):
    if i not in seen:
        orbit = []
        j = i
        while j not in seen:
            orbit.append(j)
            seen.add(j)
            j = 2*j % 85
        orbits.append(orbit)

def build(mask, pins):
    A = sorted(i for k, orb in enumerate(orbits) if mask >> k & 1 for i in orb)
    assert len(A) == 32 and set(pins) <= set(A)
    cols = [i for i in A if i not in pins]
    idx = {i: k for k, i in enumerate(cols)}
    classes = [[] for _ in range(85)]
    sums = [[0]*29 for _ in range(85)]
    for i, j in combinations(A, 2):
        s = (i+j) % 85
        w = inv(Z[i] ^ Z[j])
        row = [0]*29
        for v in (i, j):
            if v in idx:
                row[idx[v]] = w
                sums[s][idx[v]] ^= w
        classes[s].append(((i,j), row))
    assert all(len(c) % 2 == 0 for c in classes)
    return A, cols, classes, sums

def insert(basis, row):
    r = row.copy()
    for j in range(len(r)):
        a = r[j]
        if not a:
            continue
        if j not in basis:
            basis[j] = [mul(x, inv(a)) for x in r]
            return a
        for k in range(j, len(r)):
            r[k] ^= mul(a, basis[j][k])
    return 0

def det(M):
    M = [r.copy() for r in M]
    n = len(M)
    assert all(len(r) == n for r in M)
    d = 1
    for j in range(n):
        k = next((k for k in range(j,n) if M[k][j]), None)
        if k is None:
            return 0
        M[j], M[k] = M[k], M[j]
        p = M[j][j]
        d = mul(d, p)
        for k in range(j+1,n):
            if M[k][j]:
                q = mul(M[k][j], inv(p))
                for l in range(j,n):
                    M[k][l] ^= mul(q, M[j][l])
    return d

print("field=0x11d, zeta image =", hex(Z[1]))
for mask, pins in [(0x262,(1,2,4)), (0xc14,(3,6,11))]:
    A, cols, classes, sums = build(mask, pins)
    basis, selected = {}, []
    for s, row in enumerate(sums):
        if insert(basis, row):
            selected.append(s)
    piv = sorted(basis)
    d = det([[sums[s][j] for j in piv] for s in selected])
    assert d
    print(hex(mask), "pins", pins, "orbit seeds",
          [o[0] for k,o in enumerate(orbits) if mask >> k & 1])
    print("class size:frequency", sorted(Counter(map(len,classes)).items()))
    print("rank", len(piv), "minor rows", selected, "minor columns",
          [cols[j] for j in piv], "det", hex(d))
```
