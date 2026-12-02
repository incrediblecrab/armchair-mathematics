```python
import numpy as np
from collections import Counter

# F8 = F2[z]/(z^3+z+1); bit j of a field element is its z^j coefficient.
def mul(a, b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 11
    return v

m = [[mul(a, b) for b in range(8)] for a in range(8)]
div = [[next((h for h in range(8) if b and m[h][b] == a), 0)
        for b in range(8)] for a in range(8)]

# In a packed polynomial, bits 3i..3i+2 hold the coefficient of x^i.
mask = (1 << 15) - 1
raw = np.arange(1 << 15, dtype=np.uint16)
mt = np.array(m, dtype=np.uint16)
tab = np.zeros((8, len(raw)), dtype=np.uint16)
for i in range(5):
    tab |= mt[:, (raw >> (3*i)) & 7] << (3*i)
T = tab.tolist()

def scale(h, w):
    s = T[h]
    return s[w & mask] | (s[(w >> 15) & mask] << 15) | (s[w >> 30] << 30)

def coeffs(w, n):
    return tuple((w >> (3*i)) & 7 for i in range(n))

# All monic quintics B with B(0) nonzero. Compute x^j mod B in parallel.
bs = raw[(raw & 7) != 0]
xp = [np.ones_like(bs)]
for j in range(10):
    v = xp[-1]
    xp.append(((v << 3) & mask) ^ tab[v >> 12, bs])

def quotient(f, b):
    c = 0
    for j in range(5, -1, -1):
        h = f >> (3*(5+j))
        c |= h << (3*j)
        f ^= scale(h, b) << (3*j)
    assert f == 0
    return c

# Store M as [[p,t*q],[t*r,s]], x=t^2. At each step the top row
# forces the last coefficient. Rejection step 23 means a nonidentity residue.
def peel(A, D, B, C):
    s = 1 ^ (D << 18)
    p, q, r = s ^ (A << 33), B << 15, C << 15
    rev = []
    for length in range(22, 0, -1):
        j = length // 2
        if length % 2 == 0:
            a, b = p >> (3*j), q >> (3*(j-1))
        else:
            a, b = q >> (3*j), p >> (3*j)
        if not (0 < a < 8 and 0 < b < 8):
            return 23-length, None
        h = div[a][b]
        rev.append(h)
        if length % 2 == 0:
            p ^= scale(h, q) << 3
            r ^= scale(h, s)
        else:
            q ^= scale(h, p)
            s ^= scale(h, r) << 3
    if (p, q, r, s) != (1, 0, 0, 1):
        return 23, None
    return 0, tuple(reversed(rev))

def replay(word):
    l, r = [0]*19, [0]*19
    vertices = []
    for j, h in enumerate(word):
        side = j % 2
        new, fixed = (l, r) if side == 0 else (r, l)
        new[0] ^= h
        for i in range(2, 19):
            rhs = m[r[0]][l[i-2]] if i % 4 in (2, 3) else m[l[0]][r[i-2]]
            new[i] = fixed[i] ^ rhs
            if side == 0 and i == 2:
                l[1] = l[2]
        vertices.append((side, tuple(new)))
    assert not any(l) and not any(r)
    residuals = []
    for j, (side, v) in enumerate(vertices):
        w = vertices[(j+1) % 22][1]
        left, right = (v, w) if side == 0 else (w, v)
        assert left[1] == left[2] and right[1] == 0
        for i in range(2, 19):
            rhs = m[right[0]][left[i-2]] if i % 4 in (2, 3) else m[left[0]][right[i-2]]
            residuals.append(left[i] ^ right[i] ^ rhs)
    distinct = len(set(vertices))
    assert distinct == 22 and not any(residuals)
    return distinct, len(residuals), sum(bool(v) for v in residuals)

by_pair = np.zeros((7, 4096), dtype=np.int32)
failed = Counter()
first = None
complete = 0
for A in range(1, 8):
    # Test xD^2 + A(1+x^6 D) == 0 mod B for every monic
    # D=x^4+d3*x^3+d2*x^2+d1*x+d0. Split off (d0,d1) and (d2,d3).
    base = xp[9] ^ tab[A, 1 ^ xp[10]]
    terms = [np.stack([tab[m[h][h], xp[2*i+1]] ^ tab[m[A][h], xp[6+i]]
                       for h in range(8)]) for i in range(4)]
    low = (terms[1][:, None, :] ^ terms[0][None, :, :]).reshape(64, -1)
    high = (base ^ terms[3][:, None, :] ^ terms[2][None, :, :]).reshape(64, -1)
    good_A = 0
    for hi in range(64):
        lows, indices = np.nonzero(low == high[hi])
        for lo, idx in zip(lows.tolist(), indices.tolist()):
            di = (hi << 6) | lo
            D, B = (1 << 12) | di, (1 << 15) | int(bs[idx])
            by_pair[A-1, di] += 1
            f = scale(A, 1 ^ (D << 18))
            for i, h in enumerate(coeffs(D, 5)):
                f ^= m[h][h] << (3*(2*i+1))
            C = quotient(f, B)
            step, word = peel(A, D, B, C)
            if step:
                failed[step] += 1
            else:
                good_A += 1
                check = replay(word)
                if first is None:
                    first = (A, coeffs(D, 5), coeffs(B, 6), coeffs(C, 6), word, check)
    complete += good_A
    print("A, quintic divisors across D, complete:", A, int(by_pair[A-1].sum()), good_A)

total = int(by_pair.sum())
assert total == complete + sum(failed.values())
print("pairs tested:", by_pair.size, "divisors:", total, "complete:", complete)
print("divisors per (A,D) -> number of pairs:", sorted(Counter(by_pair.ravel().tolist()).items()))
print("first failed reverse peel (1-based) -> count:", sorted(failed.items()))
print("first witness: A, D/B/C low-to-high, forward increments,",
      "(distinct vertices, cyclic equation (1) checks, nonzero residuals):", first)
```
