```python
from itertools import product
from collections import deque
import networkx as nx

# Explicit interpretation, since no edge-length table or switch indices were given:
# unit rims U_i U_{i+1}, V_i V_{i+1}; cap spokes of length c >= 2t;
# rungs U_i V_i of length r; diagonals of length d in either orientation.
# Test BOTH orientations at EVERY position, so the two switch indices need not be guessed.
def palette(t):
    b, q = 2*t-1, 4*t-1
    A = [sum(1 << ((j+2*s) % q) for s in range(b)) for j in range(q)]
    return b, q, A

def path_ok(b, length, overlap):
    return (overlap if length % 2 else b-overlap) <= length//2

def offset(q, r, d):
    # Lengths have been clipped to q (odd) or q-1 (even).
    return (r % 2 if (r-d) % 2 else q+1-d) % q

cases = 0
mt = 0
for t in range(2, 25):
    b, q, A = palette(t)
    H = (1 << b)-1
    cap = [(H & a).bit_count() for a in A]
    assert all(path_ok(b, c, x) for c in (2*t, 2*t+1) for x in cap)
    overlap = [(A[0] & a).bit_count() for a in A]
    assert overlap[1] == overlap[-1] == 0
    count = 0
    for r, d in product(range(1, q+1), repeat=2):
        # A triangular cell has perimeter 1+r+d. If odd, it must be >=4t+1.
        if (r-d) % 2 == 0 and r+d < 4*t:
            continue
        h = offset(q, r, d)
        assert path_ok(b, r, overlap[h]), (t, r, d, h)
        assert all(path_ok(b, d, overlap[(h+s) % q]) for s in (-1, 1)), (t,r,d,h)
        count += 1
    cases += count
    for m in range(4*t+3, 100, 2):
        # Closed m-step walk around C_q with backtracks for the excess length.
        J = list(range(q)) + [0, 1]*((m-q)//2)
        assert len(J) == m and all((J[(i+1)%m]-J[i]) % q in (1,q-1) for i in range(m))
        mt += 1
    if t in (2, 3, 24):
        print("t, target, min/max cap overlap, certified length classes:",
              t, (q,b), (min(cap), max(cap)), count)
print("certified (t,r,d) classes:", cases, "; admissible (m,t) pairs through m=99:", mt)

# Independently expand the starting example and check the paper's definition edge by edge.
t, m, c, r, d = 2, 11, 4, 2, 6
switches = {0, m//2}
b, q, A = palette(t)
full = (1 << q)-1
J = list(range(q)) + [0, 1]*((m-q)//2)
h = offset(q, r, d)
G = nx.Graph()
color = {2*m: (1 << b)-1, 2*m+1: (1 << b)-1}
for i in range(m):
    color[i], color[m+i] = A[J[i]], A[(J[i]+h)%q]

def take(bits, n):
    result = 0
    for _ in range(n):
        low = bits & -bits
        assert low
        result |= low
        bits ^= low
    return result

def path(u, v, length):
    x, y = color[u], color[v]
    z = y
    if length % 2:
        keep = x & ~y
        z = keep | take(full & ~(x|y), b-keep.bit_count())
    seq = [x]
    for _ in range(length//2):
        new = x
        if x != z:
            new = (x ^ take(x & ~z, 1)) | take(z & ~x, 1)
        seq.extend([take(full & ~(x|new), b), new])
        x = new
    assert x == z
    if length % 2:
        seq.append(y)
    assert len(seq) == length+1 and seq[-1] == y
    prev = u
    for mask in seq[1:-1]:
        w = len(color)
        color[w] = mask
        G.add_edge(prev,w)
        prev = w
    G.add_edge(prev,v)

for i in range(m):
    j = (i+1) % m
    path(i,j,1)
    path(m+i,m+j,1)
    path(2*m,i,c)
    path(2*m+1,m+i,c)
    path(i,m+i,r)
    path(j,m+i,d) if i in switches else path(i,m+j,d)

def odd_return(s):
    todo = deque([(s,0)])
    seen = {(s,0)}
    while todo:
        v, dist = todo.popleft()
        for w in G[v]:
            nd = dist+1
            if w == s and nd % 2:
                return nd
            state = (w, nd % 2)
            if state not in seen:
                seen.add(state)
                todo.append((w,nd))
    return float("inf")

assert set(color) == set(G)
assert all(x.bit_count() == b and x & ~full == 0 for x in color.values())
assert all(color[u] & color[v] == 0 for u,v in G.edges)
print("explicit starting graph: vertices, edges, planar, odd girth, verified coloring, offset:",
      len(G), G.number_of_edges(), nx.check_planarity(G)[0],
      min(map(odd_return,G)), (q,b), h)
```
