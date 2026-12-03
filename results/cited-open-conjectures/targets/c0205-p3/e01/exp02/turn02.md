```python
from itertools import product

# Test a uniform certificate for the first heavy arc e = X^0_0 -> Y^0_1.
# Vertex labels are (bank, fiber, index), with X=0 and Y=1.
u, v = (0, 0, 0), (1, 0, 1)
short = [u, (1, 0, 0), (0, 0, 1), v]

def arc(L, s, r, a, b):
    B, f, i = a
    C, g, j = b
    if f != g:
        return C == B and j == (i + r[B]) % L
    return ((C == (B ^ (i % 2 == 0)) and j == (i+1) % L)
            or (C == B and j == (i+s[B]) % L)
            or (B == 0 and C == 1 and j == i))

def shift_prefix(L, s):
    # From 0, reach [2,m] by +s without visiting 1. If s>m,
    # successive indices descend by L-s < m until they enter [2,m].
    p = [0, s]
    while p[-1] > L//2:
        p.append(p[-1] - (L-s))
    assert 2 <= p[-1] <= L//2
    return p

def cross_to_Y(L, f, i, j):
    # From X_i follow +1 to index j, then use X_j -> Y_j if needed.
    B = 0
    p = [(B, f, i)]
    while i != j:
        B ^= i % 2 == 0
        i = (i+1) % L
        p.append((B, f, i))
    if B == 0:
        p.append((1, f, j))
    return p

def erase_loops(walk):
    p, at = [], {}
    for w in walk:
        if w in at:
            while p[-1] != w:
                del at[p.pop()]
        else:
            at[w] = len(p)
            p.append(w)
    return p

def home_path(L, sx, sy):
    left = [(0, 0, i) for i in shift_prefix(L, sx)]
    right = [(1, 0, (1-i) % L) for i in reversed(shift_prefix(L, sy))]
    a, b = left[-1][2], right[0][2]
    assert 2 <= a <= L//2 < b < L
    return erase_loops(left + cross_to_Y(L, 0, a, b)[1:] + right[1:])

def other_path(L, f, rx, ry):
    return [u] + cross_to_Y(L, f, rx, (1-ry) % L) + [v]

def check(L, s, r, p):
    assert p[0] == u and p[-1] == v and len(set(p)) == len(p)
    assert all((a,b) != (u,v) and arc(L,s,r,a,b) for a,b in zip(p,p[1:]))

# These tests factor exactly: the home bypass uses only s_X,s_Y;
# the other-fiber bypass uses only r_X,r_Y and has disjoint support.
ns = nr = tuples = 0
for m in range(2, 41):
    L = 2*m
    check(L,(2,2),(0,0),short)
    for sx, sy in product(range(2,L), repeat=2):
        p = home_path(L,sx,sy)
        check(L,(sx,sy),(0,0),p)
        assert all(w[1] == 0 and w not in short[1:-1] for w in p[1:-1])
        ns += 1
    for rx, ry in product(range(L), repeat=2):
        p = other_path(L,1,rx,ry)
        check(L,(2,2),(rx,ry),p)
        assert all(w[1] == 1 for w in p[1:-1])
        nr += 1
    tuples += (L-2)**2 * L**2
print("m=2..40; home shift pairs, other shift pairs, certified tuples:", ns,nr,tuples)

# Check the matching upper certificate from the actual adjacency relation.
# For t fibers the off-fiber shift goes to each g != f, and k=t+1.
L, s, r = 8, (7,6), (2,3)
for t in range(2,7):
    vertices = list(product(range(2),range(t),range(L)))
    cut = {w for w in vertices if w != v and arc(L,s,r,u,w)}
    paths = [short,home_path(L,*s)] + [other_path(L,f,*r) for f in range(1,t)]
    used = set()
    for p in paths:
        check(L,s,r,p)
        inside = set(p[1:-1])
        assert inside.isdisjoint(used)
        used.update(inside)
    assert cut == {p[1] for p in paths} and len(cut) == len(paths) == t+1
    print("fibers, exact deleted-arc cut:", t,len(cut))
    if t == 2:
        print("sample paths:", paths, "matching separator:", sorted(cut))
```
