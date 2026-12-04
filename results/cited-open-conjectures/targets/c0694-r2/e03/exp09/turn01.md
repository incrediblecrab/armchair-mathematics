```python
import itertools
import random
from collections import Counter
import numpy as np

# Field label a+5*b means a+b*z, z^2=2 over F_5.
F = range(25)
def mul(x, y):
    a, b, c, d = x % 5, x // 5, y % 5, y // 5
    return (a*c + 2*b*d) % 5 + 5*((a*d + b*c) % 5)
def sub(x, y):
    return (x % 5 - y % 5) % 5 + 5*((x // 5 - y // 5) % 5)

sq = {mul(x, x) for x in range(1, 25)}
fourth = {mul(x, x) for x in sq}
nu = 5
assert (len(sq), len(fourth)) == (12, 6) and nu not in sq
inv = {x: next(y for y in F if mul(x, y) == 1) for x in range(1, 25)}
norm = np.zeros((25, 25, 25), dtype=np.int16)
kind = np.zeros((25, 25), dtype=np.int16)
abit = np.zeros_like(kind)
for u, v in itertools.permutations(F, 2):
    d = sub(v, u)
    h = 1 if d in sq else nu
    s = mul(d, inv[h])  # x = r_C a_t, where a_t(y) = s*y + u
    assert s in sq
    norm[u,v] = [mul(sub(y, u), inv[s]) for y in F]
    kind[u,v], abit[u,v] = int(h != 1), int(s not in fourth)

pairs = list(itertools.combinations(F, 2))
T = np.tile(np.arange(25), (300, 1))
for k, (i, j) in enumerate(pairs):
    T[k,i], T[k,j] = j, i
rr = np.arange(300)[:,None]

# Allow even independent weight tables for the two normalized last pairs.
# Within each table absorb the digit-zero weights into one constant bit.
start = {}
width = 1
for i in range(1, 22):
    start[i] = width
    width += 22 - i
assert width == 232

def features(g):
    x = np.asarray(g)[T]  # t g: swap input positions first
    u, v = x[:,23], x[:,24]
    p = norm[u[:,None], v[:,None], x[:,:23]]
    k = p.argmin(axis=1)
    p = p[rr, (k[:,None] + np.arange(23)) % 23]
    types = kind[u,v]
    w = [1 << (width*int(h)) for h in types]
    for i in range(1, 22):
        digit = (p[:,i+1:] < p[:,i,None]).sum(axis=1)
        for t in np.flatnonzero(digit):
            w[t] |= 1 << (width*int(types[t]) + start[i] + int(digit[t])-1)
    return w, abit[u,v]

def reduce_row(x, basis):
    for j in sorted(basis, reverse=True):
        if (x >> j) & 1:
            x ^= basis[j]
    return x

# Exactly 150 of the 300 offset slopes must be non-fourth-powers.
# Thus their bits sum to zero in F_2, a necessary linear equation in
# the bits of the weight slopes. Translation weights cannot affect it.
rng = random.Random(250023)
basis = {}
rhsbit = 2*width
for row in range(640):
    g = list(F)
    rng.shuffle(g)
    if sum(g[i] > g[j] for i,j in pairs) % 2 == 0:
        g[0], g[1] = g[1], g[0]
    w, a = features(g)
    eq = (int(a.sum()) % 2) << rhsbit
    for z in w:
        eq ^= z
    assert eq >> rhsbit == 0
    rem = reduce_row(eq, basis)
    if rem:
        basis[rem.bit_length()-1] = rem
    if row+1 in (128, 256, 384, 480, 640):
        print("odd rows, binary rank:", row+1, len(basis))

g = list(F)
g[0], g[1] = 1, 0
w, a = features(g)
# Equal reduced forms mean equal offset bits for EVERY weight table
# satisfying the sampled necessary equations, not just for sampled weights.
forms = [reduce_row(z, basis) | (int(b) << rhsbit) for z,b in zip(w,a)]
all_counts = Counter(forms)
inside = Counter(f for f,(i,j) in zip(forms,pairs) if j < 23)
print("test g=(0 1); multiplicities of forced-equal offset bits:",
      sorted(all_counts.values(), reverse=True))
print("first-23-only swaps:", sorted(inside.values(), reverse=True))
print("universal slope obstruction:", max(all_counts.values()) > 150)
```
