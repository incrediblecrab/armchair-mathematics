```python
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial
import sympy as s

def graph(r):
    out = [sum(1 << (d*r+j) for d in range(5) if (d-c) % 5 in (1, 2)
               for j in range(r)) for c in range(5) for _ in range(r)]
    for j in range(1, r):
        a, b, d = 0, r+j, 3*r+j
        for u, v in ((a, b), (b, d), (d, a)):
            assert out[u] >> v & 1 and not (out[v] >> u & 1)
            out[u] ^= 1 << v
            out[v] |= 1 << u
    assert all(row.bit_count() == 2*r for row in out)
    assert all(sum(row >> v & 1 for row in out) == 2*r for v in range(5*r))
    return out

def arc(out, u, v):
    return (out[u] >> v) & 1

# Test the actual lexicographic assignment, including noncanonical paths.
r = 4
out = graph(r)
pairs = list(combinations(range(r), 2))
F = dict.fromkeys(pairs, 0)
for labels in product(range(r), repeat=4):
    U = tuple(c*r+j for c, j in enumerate(labels, 1))
    paths = [p for p in permutations(U)
             if all(arc(out, u, v) for u, v in zip(p, p[1:]))]
    assigned = [next((p for p in paths if arc(out, a, p[0])
                      and arc(out, p[-1], a)), None) for a in range(r)]
    for a, b in pairs:
        together = assigned[a] is not None and assigned[a] == assigned[b]
        assert together == (a != 0 or labels[0] == 0)
        F[a, b] += together
print("r=4: F =", F, "M =", sum(F.values()))

# Group balanced ten-vertex sets by the zero flags of A,B,D and by
# t = number of shared nonzero labels in B,D. No other equality affects an arc.
def hamilton(out, vertices):
    rows = [sum(arc(out, u, v) << j for j, v in enumerate(vertices))
            for u in vertices]
    full = (1 << len(vertices)) - 1
    @cache
    def paths(mask, last):
        if mask == full:
            return rows[last] & 1
        moves = rows[last] & (full ^ mask)
        count = 0
        while moves:
            bit = moves & -moves
            moves ^= bit
            count += paths(mask | bit, bit.bit_length()-1)
        return count
    return paths(1, 0)  # fixed starting vertex, so no rotation divisor

R = s.symbols("r")
n = R-1
choose2 = R*n/2
out5 = graph(5)  # all equality types fit in labels 0,...,4
N = 0
for za, zb, zd in product(range(2), repeat=3):
    b, d = 2-zb, 2-zd
    A = [0, 1] if za else [1, 2]
    B = [0]*zb + list(range(1, b+1))
    hrow = []
    for t in range(min(b, d)+1):
        D = [0]*zd + list(range(1, t+1)) + list(range(b+1, b+d-t+1))
        vertices = [5*c+j for c, js in enumerate((A, B, [0,1], D, [0,1]))
                    for j in js]
        h = hamilton(out5, vertices)
        hrow.append(h)
        waysBD = s.ff(n, b+d-t)/(factorial(t)*factorial(b-t)*factorial(d-t))
        waysA = n if za else n*(n-1)/2
        N += h * waysA * waysBD * choose2**2
    print("zero flags A,B,D =", (za, zb, zd), "Hamilton counts for t=0,...:", hrow)

N = s.Poly(N, R)
print("N2(r) =", s.factor(N.as_expr()))
print("degree, leading coefficient =", N.degree(), N.LC())

# Recover the proposed partition certificate: 10*N2 = sum P[q]*(r-1)_q.
diff = [10*int(N.eval(i)) for i in range(1, N.degree()+2)]
P = []
for q in range(N.degree()+1):
    assert diff[0] % factorial(q) == 0
    P.append(diff[0] // factorial(q))
    diff = [y-x for x, y in zip(diff, diff[1:])]
assert s.Poly(sum(v*s.ff(n, q) for q, v in enumerate(P)), R) == 10*N
print("surviving rooted partitions P[0..10] =", P)

# Independent direct count in the original graph, rooted at the smaller A vertex.
def direct(r):
    out = graph(r)
    full = (1 << (5*r))-1
    classes = [((1 << r)-1) << (c*r) for c in range(5)]
    def walk(root, last, used, available, length):
        if length == 10:
            return arc(out, last, root)
        moves = out[last] & available
        total = 0
        while moves:
            bit = moves & -moves
            moves ^= bit
            v = bit.bit_length()-1
            cls = classes[v//r]
            blocked = cls if used & cls else bit
            total += walk(root, v, used | bit, available & ~blocked, length+1)
        return total
    return sum(walk(a, a, 1 << a, full ^ ((1 << (a+1))-1), 1)
               for a in range(r-1))

for r in (2, 3, 4):
    value = direct(r)
    assert value == N.eval(r)
    print("independent direct N2", r, value)

for r in (2, 3, 4, 5, 10, 47):
    p = r*(r-1)
    doubled = comb(r-1, 2)*p**4 + (r-1)**2*p**3
    M = comb(r-1, 2)*r**4 + (r-1)*r**3
    print("r, M, exact ABCDEABCDE, full N2:", r, M, doubled, N.eval(r))

# Uniform witness: use the same label within each ABCDE block.
for r in (*range(1, 13), 47):
    out = graph(r)
    for k in range(1, r+1):
        cycle = [c*r+i for i in range(k) for c in range(5)]
        assert len(set(cycle)) == 5*k
        assert all(arc(out, u, v) for u, v in zip(cycle, cycle[1:] + cycle[:1]))
print("all-k witnesses verified: blocks A_i B_i C_i D_i E_i, i=0,...,k-1")
```
