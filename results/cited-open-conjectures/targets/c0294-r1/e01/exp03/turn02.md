```python
from functools import cache
from math import comb
import sympy as s

def graph(r):
    out = [sum(1 << (d*r+j) for d in range(5) if (d-c) % 5 in (1, 2)
               for j in range(r)) for c in range(5) for _ in range(r)]
    for j in range(1, r):
        a, b, d = 0, r+j, 3*r+j
        for u, v in ((a, b), (b, d), (d, a)):
            assert (out[u] >> v) & 1 and not ((out[v] >> u) & 1)
            out[u] ^= 1 << v
            out[v] |= 1 << u
    assert all(row.bit_count() == 2*r for row in out)
    assert all(sum((row >> v) & 1 for row in out) == 2*r for v in range(5*r))
    return out

@cache
def hamilton(rows):
    full = (1 << len(rows))-1
    @cache
    def walk(mask, last):
        if mask == full:
            return rows[last] & 1
        moves = rows[last] & ~mask
        total = 0
        while moves:
            bit = moves & -moves
            moves ^= bit
            total += walk(mask | bit, bit.bit_length()-1)
        return total
    return walk(1, 0)

# Enumerate equality partitions directly. Name the two positions of each
# class temporarily; 0 is the marker block, new blocks appear in order.
def core(prefix=(), q=0):
    if len(prefix) == 6:
        yield prefix, q
        return
    for x in range(q+2):
        if len(prefix) % 2 and x == prefix[-1]:
            continue
        yield from core(prefix + (x,), max(q, x))

def extend(q):
    # Two distinct ordered labels, producing 0, 1, or 2 new blocks.
    return ((q, (q+1)*q), (q+1, 2*(q+1)), (q+2, 1))

out = graph(7)
raw = [0]*11
for labels, q in core():
    # Only the A, B, D labels affect arcs; C, E labels affect block counts.
    vertices = [7*c+x for c, x in zip((0, 0, 1, 1, 3, 3), labels)]
    vertices += [14, 15, 28, 29]
    rows = tuple(sum(((out[u] >> v) & 1) << j for j, v in enumerate(vertices))
                 for u in vertices)
    h = hamilton(rows)
    for qc, nc in extend(q):
        for qe, ne in extend(qc):
            raw[qe] += 10*h*nc*ne

# Each rooted word with a surviving partition has exactly 2^5 namings.
assert all(x % 32 == 0 for x in raw)
P = [x//32 for x in raw]
print("surviving rooted partitions P[0..10]:", P)

r = s.symbols("r")
N = sum(p*s.ff(r-1, q) for q, p in enumerate(P))/10
expected = r**2*(r-1)**4*(24*r**4-52*r**3+99*r**2-120*r+52)/2
assert s.expand(N-expected) == 0  # compare coefficients, not Poly domains
print("partition-derived N2:", s.factor(N))

# Independent vertex-level DFS: root at the smaller of the two A vertices.
def direct(r, out, doubled=False):
    classes = [((1 << r)-1) << (c*r) for c in range(5)]
    def walk(root, last, used, available, length):
        if length == 10:
            return (out[last] >> root) & 1
        moves = out[last] & available
        if doubled:
            moves &= classes[(last//r+1) % 5]
        total = 0
        while moves:
            bit = moves & -moves
            moves ^= bit
            v = bit.bit_length()-1
            cls = classes[v//r]
            blocked = cls if used & cls else bit
            total += walk(root, v, used | bit, available & ~blocked, length+1)
        return total
    full = (1 << (5*r))-1
    return sum(walk(a, a, 1 << a, full ^ ((1 << (a+1))-1), 1)
               for a in range(r-1))

print("r | M | exact ABCDEABCDE | full N2")
for m in (2, 3, 4, 5, 10, 47):
    p = m*(m-1)
    M = comb(m-1, 2)*m**4 + (m-1)*m**3
    doubled = comb(m-1, 2)*p**4 + (m-1)**2*p**3
    count = int(N.subs(r, m))
    if m <= 4:
        out = graph(m)
        assert direct(m, out) == count
        assert direct(m, out, doubled=True) == doubled
    print(m, M, doubled, count, flush=True)

for m in (*range(1, 13), 47):
    out = graph(m)
    for k in range(1, m+1):
        cycle = [c*m+i for i in range(k) for c in range(5)]
        assert len(set(cycle)) == 5*k
        assert all((out[u] >> v) & 1 for u, v in zip(cycle, cycle[1:] + cycle[:1]))
print("all-k witnesses verified: concatenate A_i B_i C_i D_i E_i for i=0,...,k-1, then close")
```
