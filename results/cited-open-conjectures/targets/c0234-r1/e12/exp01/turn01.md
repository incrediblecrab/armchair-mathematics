```python
import itertools
import numpy as np

# Index edge 0 by the low two bits; digit d denotes the weight d+1.
def digits(code, n):
    return tuple(1 + ((int(code) >> (2*i)) & 3) for i in range(n))

# Contribution to tr(W^(2j)) anchored at the lowest vertex of a lifted
# closed walk. Every direction sequence has j backward and j forward steps.
E = np.array([digits(c, 4) for c in range(256)], dtype=np.int64).T
lut = np.zeros(256, dtype=np.int64)
for j in range(1, 5):
    total = np.zeros(256, dtype=np.int64)
    for backward in itertools.combinations(range(2*j), j):
        pos, lo, edges = 0, 0, []
        for t in range(2*j):
            if t in backward:
                pos -= 1
                edges.append(pos)
                lo = min(lo, pos)
            else:
                pos += 1
        assert pos == 0
        total += E[np.array(edges) - lo].prod(axis=0)
    lut += (total % 5) << (8*(j-1))

def keys(code, nwindows, sign):
    packed = sum(lut[(code >> (2*i)) & 255] for i in range(nwindows))
    return sum(5**j * ((sign*((packed >> (8*j)) & 255)) % 5)
               for j in range(4))

# Product of [[1,e*t],[1,0]] over one segment. The trace of the product
# around the cycle has coefficient S_j at t^j (positive matching weights).
def segment(header, gap):
    N, deg = 4**gap, (3+gap+1)//2
    fill = np.arange(N)
    weights = list(digits(header, 3)) + [
        (1 + ((fill >> (2*i)) & 3)).astype(np.int16)[:, None, None]
        for i in range(gap)]
    m = np.zeros((N, 2, 2, deg+1), dtype=np.int16)
    m[:, 0, 0, 0] = m[:, 1, 1, 0] = 1
    for e in weights:
        v = np.zeros_like(m)
        v[:, :, 0, :] = (m[:, :, 0, :] + m[:, :, 1, :]) % 5
        v[:, :, 1, 1:] = (e * m[:, :, 0, :-1]) % 5
        m = v
    return m

# Layout A(3), X(5), B(3), Y(6); e_0=1 fixes the low digit of A.
X, Y = np.arange(4**5), np.arange(4**6)
left = {a: segment(a, 5) for a in range(0, 64, 4)}
right = [segment(b, 6).transpose(0, 2, 1, 3).copy() for b in range(64)]
counts = np.zeros(9, dtype=np.int64)
best = None
for a, C in left.items():
    for b, D in enumerate(right):
        # The 17 windows have starting positions 0..7 and 8..16.
        # Each sees just one gap; even separator-only monomials count once.
        kx = keys(a + (X << 6) + (b << 16), 8, 1)
        ky = keys(b + (Y << 6) + (a << 18), 9, -1)
        hx = np.bincount(kx, minlength=625)
        hy = np.bincount(ky, minlength=625)
        for j in range(5):
            nkey = 5**j
            counts[j] += (hx.reshape(-1, nkey).sum(axis=0)
                          @ hy.reshape(-1, nkey).sum(axis=0))

        mult = hx[ky]
        iy = np.repeat(Y, mult)
        starts = np.cumsum(hx) - hx
        ranks = np.arange(len(iy)) - np.repeat(np.cumsum(mult)-mult, mult)
        ix = np.argsort(kx, kind="stable")[starts[ky[iy]] + ranks]
        assert len(ix) == hx @ hy
        for j in range(5, 9):
            # C has degree <=4 and D degree <=5. D's matrix indices
            # were transposed, so this dot product takes the matrix trace.
            u = C[ix, :, :, j-5:5]
            v = D[iy, :, :, j-4:6][:, :, :, ::-1]
            keep = np.einsum("iabc,iabc->i", u, v) % 5 == 0
            ix, iy = ix[keep], iy[keep]
            counts[j] += len(ix)
        for x, y in zip(ix, iy):
            w = digits(a, 3) + digits(x, 5) + digits(b, 3) + digits(y, 6)
            if best is None or w < best:
                best = w

print("Normalized survivor counts S_0(unfiltered) through S_8:", counts.tolist())
assert counts[0] == 4**16 and counts[1] == (4**16-1)//5

if best is not None:
    e = best
    print("Lexicographically first weights:", e)
    def path(weights):
        p, q = [1]+[0]*8, [1]+[0]*8
        for w in weights:
            p, q = q, [q[0]] + [q[j]+w*p[j-1] for j in range(1, 9)]
        return q
    a, b = path(e[:-1]), path(e[1:-2])
    sums = [a[j] + e[-1]*b[j-1] for j in range(1, 9)]
    print("Integer matching sums:", sums)
    assert all(s % 5 == 0 for s in sums)

    h = [1]
    for w in e[:-1]:
        h.append(pow(w*h[-1], -1, 5))
    c = -e[-1]*h[-1] % 5
    word = h + [-v*(pow(c, -1, 5) if i % 2 == 0 else c) % 5
                for i, v in enumerate(h)]
    print("C, alternating increments (left first):", c, word)

    l, r = [0]*31, [0]*31
    vertices = [(0, tuple(l)), (1, tuple(r))]
    for step, d in enumerate(word):
        side = step % 2
        new, fixed = (l, r) if side == 0 else (r, l)
        new[0] = (new[0] + d) % 5
        for i in range(2, 31):
            rhs = r[0]*l[i-2] if i % 4 >= 2 else l[0]*r[i-2]
            new[i] = (rhs - fixed[i]) % 5
            if i == 2 and side == 0:
                l[1] = l[2]
        vertices.append((side, tuple(new)))
    closed = vertices[-2:] == vertices[:2]
    V = vertices[:-2]
    residuals = []
    for (s, u), (t, v) in zip(V, V[1:]+V[:1]):
        assert s != t
        l, r = (u, v) if s == 0 else (v, u)
        assert l[1] == l[2] and r[1] == 0
        for i in range(2, 31):
            rhs = r[0]*l[i-2] if i % 4 >= 2 else l[0]*r[i-2]
            residuals.append((l[i]+r[i]-rhs) % 5)
    backs = sum(V[i] == V[i-2] for i in range(34))
    print("Both endpoints returned, distinct vertices, cyclic backtracks,",
          "zero residuals / total:", closed, len(set(V)), backs,
          residuals.count(0), "/", len(residuals))
    assert closed and len(set(V)) == 34 and backs == 0 and not any(residuals)
```
