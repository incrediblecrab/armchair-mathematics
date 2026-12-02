```python
from itertools import product
from math import prod
import numpy as np

F = (1, 2, 3, 4)
pairs = list(product(F, repeat=2))
lut = np.zeros((5, 5, 5, 5), dtype=np.uint16)
for w, b, c, a in product(range(5), repeat=4):
    lut[w, b, c, a] = sum(
        1 << i for i, (x, y) in enumerate(pairs)
        if (w + y*b - x*c + x*y*a) % 5 == 0
    )
pop = np.array([i.bit_count() for i in range(65536)], dtype=np.uint8)

# With s=z², each row stores one prefix matrix [[a,zb],[zc,d]].
# Polynomial coefficients run from constant to leading.
def identity(width):
    zero = np.zeros((1, width), dtype=np.int8)
    one = zero.copy()
    one[0, 0] = 1
    return one, zero, zero, one

def extend(matrix, choices, upper):
    a, b, c, d = matrix
    H = np.array(choices, dtype=np.int8)[None, :, None]

    def dup(v):
        return np.repeat(v, len(choices), axis=0)

    def add(v, u, shift=False):
        if shift:
            u = np.concatenate((np.zeros_like(u[:, :1]), u[:, :-1]), axis=1)
        return ((v[:, None, :] + H*u[:, None, :]) % 5).reshape(-1, v.shape[1])

    if upper:
        return dup(a), add(b, a), dup(c), add(d, c, True)
    return add(a, b, True), dup(b), add(c, d), dup(d)

def replay(h):
    word = h + tuple((-v) % 5 for v in h)
    L, R = [0]*29, [0]*29
    vertices = []
    for t, v in enumerate(word):
        left = t % 2 == 0
        old = L if left else R
        vertices.append((t % 2, tuple(old)))
        new = [(old[0] + v) % 5] + [0]*28
        if left:
            L = new
        else:
            R = new
        for i in range(2, 29):
            rhs = R[0]*L[i-2] if i % 4 in (2, 3) else L[0]*R[i-2]
            new[i] = (rhs - (R[i] if left else L[i])) % 5
            if left and i == 2:
                L[1] = L[2]

    # Recheck the cyclic vertex list, including its wraparound edge.
    residuals = []
    for t, (side, u) in enumerate(vertices):
        other, v = vertices[(t+1) % len(vertices)]
        assert other != side
        l, r = (u, v) if side == 0 else (v, u)
        assert l[1] == l[2] and r[1] == 0
        for i in range(2, 29):
            rhs = r[0]*l[i-2] if i % 4 in (2, 3) else l[0]*r[i-2]
            residuals.append((l[i] + r[i] - rhs) % 5)

    assert not any(L) and not any(R)
    assert len(set(vertices)) == 32 and not any(residuals)
    print("half h:", h)
    print("32 increments, left first from zero edge:", word)
    print("final edge: both endpoints zero; distinct side-labeled vertices:",
          len(set(vertices)), "; zero cyclic incidence residuals:", residuals.count(0),
          "of", len(residuals), flush=True)

surviving_words = [0]*7
prefixes = surviving_prefixes = 0
first = None
for fixed in product(F, repeat=4):
    start = (1, 1) + fixed
    M = identity(8)
    for t, v in enumerate(start):
        M = extend(M, (v,), t % 2 == 0)
    for t in range(6, 14):
        M = extend(M, F, t % 2 == 0)
    a, b, c, d = M
    prefixes += len(a)
    mask = np.full(len(a), 65535, dtype=np.uint16)
    for j in range(1, 8):
        mask &= lut[(a[:, j]-d[:, j]) % 5, b[:, j-1], c[:, j-1], a[:, j-1]]
        surviving_words[j-1] += int(pop[mask].sum())
    surviving_prefixes += int(np.count_nonzero(mask))
    if first is None and np.any(mask):
        row = int(np.flatnonzero(mask)[0])
        suffix = tuple(1 + ((row >> (2*i)) & 3) for i in reversed(range(8)))
        bits = int(mask[row])
        first = start + suffix + pairs[(bits & -bits).bit_length()-1]
        H = identity(9)
        for t, v in enumerate(first):
            H = extend(H, (v,), t % 2 == 0)
        diff = ((H[0]-H[3]) % 5)[0].tolist()
        assert diff == [0]*8 + [prod(first) % 5]
        print("first witness a-d, coefficients of s^0 through s^8:", diff)
        replay(first)

assert prefixes == 4**12
print("normalized 14-move prefixes:", prefixes, "; normalized halves:", prefixes*16)
print("halves surviving cumulative tests at z-degrees 2,4,...,14:", surviving_words)
print("prefixes with nonempty final mask:", surviving_prefixes)
print("result:", "32-cycle verified; girth equals 32 by the paper's lower bound"
      if first is not None else "all normalized halves excluded")
```
