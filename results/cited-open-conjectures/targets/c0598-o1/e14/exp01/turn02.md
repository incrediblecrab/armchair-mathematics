```python
from itertools import combinations
from collections import Counter

def verts(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def add(A, m):
    n = len(A)
    return tuple(a | (((m >> i) & 1) << n) for i, a in enumerate(A)) + (m,)

def seed(code):
    A = [0] * 9
    edges = list(combinations(range(4), 2)) + [(2,4),(2,5),(3,6),(3,7),(2,8),(3,8)]
    edges += [e for j,e in enumerate(combinations(range(4,9),2)) if code >> j & 1]
    for i,j in edges:
        A[i] |= 1 << j
        A[j] |= 1 << i
    return tuple(A)

def has_p6(A):
    def dfs(x, available, count):
        nxt = A[x] & available
        if count == 5:
            return bool(nxt)
        rem = available & ~A[x]
        return any(dfs(y, rem, count+1) for y in verts(nxt))
    full = (1 << len(A)) - 1
    return any(dfs(x, full ^ (1 << x), 1) for x in range(len(A)))

R = 496  # bits 4 through 8
def games(A):
    N = [a | (1 << i) for i,a in enumerate(A)]
    assert ((1 << len(A)) - 1) & ~(N[0] | N[1]) == R
    W = [R & ~n for n in N]
    while True:
        spread = []
        for m in W:
            s = 0
            for r in verts(m):
                s |= N[r] & R
            spread.append(s)
        new = W.copy()
        for x,n in enumerate(N):
            for y in verts(n):
                new[x] &= spread[y]
        if new == W:
            break
        W = new
    # All four residual private vertices are designated winning, as is
    # every added witness. First reproduce the fixed-identity parked test.
    if 48 & ~W[3] or 192 & ~W[2]:
        return 0
    # From a marked triple omitting i, send any one cop to y while
    # the other two occupy 0,1. The clique makes the latter moves legal.
    for r in [4,5,6,7,*range(9,len(A))]:
        mark = A[r] & 15
        assert mark.bit_count() == 1
        for y in range(len(A)):
            if N[y] & (15 ^ mark) and not (N[r] & W[y]):
                return 1
    return 2

def explore(code):
    counts = [Counter() for _ in range(5)]
    leaves = []
    def visit(A, depth):
        c = counts[depth]
        c["generated"] += 1
        if has_p6(A):
            return
        c["P6-free"] += 1
        g = games(A)
        if g == 0:
            return
        c["parked"] += 1
        if g == 1:
            return
        c["all direct parking moves"] += 1
        if depth == 4:
            leaves.append(A)
            return
        # The winning witnesses of each color 0,1 give a bipartite graph
        # on {4,5} x {6,7}: each witness sees exactly one in each cell.
        # All four endpoints must be covered, so it has a perfect matching.
        # Choose its two witnesses in order of their endpoint in {4,5}.
        color, side = divmod(depth, 2)
        left = 4 + side
        rights = (6,7) if side == 0 else tuple(verts(192 & ~A[-1]))
        assert len(rights) == 2-side
        for right in rights:
            fixed = (1 << color) | (1 << left) | (1 << right)
            for extra in range(1 << (depth+1)):
                # Optional adjacencies to 8 and all previous witnesses.
                visit(add(A, fixed | (extra << 8)), depth+1)
    visit(seed(code), 0)
    print("seed",code,"counts by number of designated exterior replies:")
    for d,c in enumerate(counts):
        print(d, dict(c))
    obligations = Counter()
    for A in leaves:
        missing = tuple(r for r in range(9,13)
                        if not any((A[r] & (1 << t)) and (A[t] & 3) != (A[r] & 3)
                                   for t in range(9,13)))
        obligations[len(missing)] += 1
    print("survivors by remaining 0-to-1 or 1-to-0 witness obligations:", dict(obligations))
    for A in leaves[:8]:
        print("earlier-neighbor masks after vertex 8:",
              tuple(A[i] & ((1 << i)-1) for i in range(9,13)))

for code in (413,427):
    explore(code)
```
