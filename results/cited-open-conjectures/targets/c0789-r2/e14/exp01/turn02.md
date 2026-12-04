```python
from itertools import permutations, product
from functools import lru_cache
import numpy as np

V = range(1, 8)
flags = [(i, j) for i in V for j in V if (i & j).bit_count() % 2]
core = np.zeros((7, 7), dtype=np.int16)
for h, (i, j) in enumerate(flags):
    core[i-1, j-1] = -1 if (241355904 >> h) & 1 else 1
assert np.array_equal(core @ core.T, 4*np.eye(7))
assert np.array_equal(abs(core) @ abs(core).T, 2*np.eye(7) + 2*np.ones((7, 7)))

D = [tuple(a*b % 7 for a, b in zip(p, e))
     for p in permutations((1, 2, 3)) for e in product((1, -1), repeat=3)]

def cells(j, d):
    it = iter(d)
    return [((0, int(w > 0)),) if w else ((0, 0), (next(it), 1))
            for w in core[:, j]]

# Position 14*i + 2*t + b means mobile column orbit i, offset t, sign (-1)^b.
def encode(c, offsets):
    return tuple(14*i + 2*((t + offsets[i]) % 7) + b
                 for i in range(7) for t, b in c[i])

pin = cells(0, (1, 2, 3))
rows = [[encode(pin, [0]*7)]]
for j in range(1, 7):
    out = []
    for d in D:
        c = cells(j, d)
        order = sorted(range(7), key=lambda i: -len(c[i])*len(pin[i]))
        assert len(c[order[0]])*len(pin[order[0]]) == 4
        options = []
        for n, i in enumerate(order):
            local = []
            # Translation of this mobile row pins the positive endpoint of
            # its unique common double cell with the first orbit to zero.
            for t in (range(1) if n == 0 else range(7)):
                mask = 0
                for x, a in pin[i]:
                    for y, b in c[i]:
                        mask |= 1 << (7*(a ^ b) + (y + t - x) % 7)
                if mask.bit_count() == len(c[i])*len(pin[i]):
                    local.append((t, mask))
            options.append(local)
        offsets = [0]*7
        def extend(n, used):
            if n == 7:
                assert used == (1 << 14) - 1
                out.append(encode(c, offsets))
                return
            for t, mask in options[n]:
                if not used & mask:
                    offsets[order[n]] = t
                    extend(n+1, used | mask)
        extend(0, 0)
    assert len(set(out)) == len(out)
    rows.append(out)
print("Candidates compatible with the pin, by orbit 2..7:",
      [len(rs) for rs in rows[1:]], flush=True)

# For each signed position, index all candidate rows containing it.
posts = []
for rs in rows:
    idx = [0]*98
    for u, r in enumerate(rs):
        for p in r:
            idx[p] |= 1 << u
    posts.append(idx)
full = [(1 << len(rs)) - 1 for rs in rows]

@lru_cache(None)
def neighbors(j, u, k):
    mask = full[k]
    idx = posts[k]
    for h in range(7):
        shifted = tuple(p//14*14 + (p%14 + 2*h)%14 for p in rows[j][u])
        for flip in (0, 1):
            once_or_more = twice_or_more = 0
            for p in shifted:
                b = idx[p ^ flip]
                twice_or_more |= once_or_more & b
                once_or_more |= b
            mask &= once_or_more & ~twice_or_more
            if not mask:
                return 0
    return mask

counts = [0]*8
deepest = ()
def search(chosen):
    global deepest
    k = len(chosen)
    counts[k] += 1
    if k > len(deepest):
        deepest = chosen
    if k == 7:
        return chosen
    mask = full[k]
    for j in range(1, k):
        mask &= neighbors(j, chosen[j], k)
        if not mask:
            break
    while mask:
        q = mask & -mask
        mask ^= q
        sol = search(chosen + (q.bit_length()-1,))
        if sol is not None:
            return sol
    return None

sol = search((0,))
print("Normalized compatible prefixes of lengths 1..7:", counts[1:])
print("One deepest prefix, as signed positions:",
      [rows[j][u] for j, u in enumerate(deepest)])

if sol is not None:
    W = np.zeros((56, 56), dtype=np.int16)
    W[:7, :7] = core
    for j, u in enumerate(sol):
        W[j, 7+7*j:14+7*j] = 1
        W[7+7*j:14+7*j, j] = 1
        for h in range(7):
            for p in rows[j][u]:
                i, t, b = p//14, p%14//2, p%2
                W[7+7*j+h, 7+7*i+(t+h)%7] = 1-2*b
    assert np.array_equal(W @ W.T, 11*np.eye(56))
    assert np.array_equal(abs(W) @ abs(W).T, 9*np.eye(56)+2*np.ones((56, 56)))
    A = np.zeros((112, 112), dtype=np.int16)
    A[::2, ::2] = A[1::2, 1::2] = W == 1
    A[::2, 1::2] = A[1::2, ::2] = W == -1
    I = np.eye(112, dtype=np.int16)
    P = I[np.arange(112) ^ 1]
    T = 10*I + np.ones_like(I) - P
    assert (A.sum(0) == 11).all() and (A.sum(1) == 11).all()
    assert np.array_equal(A @ A.T, T) and np.array_equal(A.T @ A, T)
    print("Verified A; zero-based antipode a -> a XOR 1:")
    for r in A:
        print("".join(map(str, r)))
```
