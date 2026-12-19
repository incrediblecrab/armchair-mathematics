```python
from itertools import combinations
from time import monotonic

# Zero-based internally: bit i in column j means that ij is blue.
seed = [0] * 29
def blue(i, j):
    seed[j] |= 1 << i

blue(0, 1)
s = 0
for x in range(2, 26, 4):
    for i, j in combinations(range(x, x + 4), 2):
        blue(i, j)
    for j in range(x, x + 3):
        blue(s, j)
    s = x + 3
for i, j in combinations(range(26, 29), 2):
    blue(i, j)
for j in (26, 27):
    blue(0, j)
for j in (26, 27, 28):
    blue(1, j)
blue(s, 28)

def certificate(cols):
    n = len(cols)
    B = [[bool(col & (1 << i)) for i in range(n)] for col in cols]
    ap = sum(B[e][a] and B[e][b] and B[d][b] and B[d][c]
             for a, b, c, d, e in combinations(range(n), 5))
    mc = sum(not (B[b][a] or B[c][b] or B[d][c] or B[e][d] or
                  B[f][e] or B[g][f] or B[h][g] or B[h][a])
             for a, b, c, d, e, f, g, h in combinations(range(n), 8))
    print("certificate N, blue edges, red MC8, blue AP5:",
          n, sum(col.bit_count() for col in cols), mc, ap, flush=True)
    print("blue predecessor masks, decimal:", *cols, flush=True)
    assert mc == ap == 0

certificate(seed)

def bits(z):
    while z:
        b = z & -z
        yield b.bit_length() - 1
        z ^= b

# F is symmetric. Each pair ij in F is joined by an increasing red
# seven-vertex path. The next column's red predecessors must be F-independent.
def neighbours_if_independent(r, F):
    nbr = 0
    for i in bits(r):
        if F[i] & r:
            return -1
        nbr |= F[i]
    return nbr

def independent_subsets(t, F):
    yield 0
    while t:
        b = t & -t
        t ^= b
        for u in independent_subsets(t & ~F[b.bit_length() - 1], F):
            yield u | b

def columns(n, M, F, existence_only=False):
    full = (1 << n) - 1
    if not any(F):
        yield 0
    for p in range(n):
        b = 1 << p
        lo = b - 1
        # p is the least blue predecessor. All earlier vertices and
        # all marked vertices above p are forced red.
        r = lo | (M & ~(lo | b))
        nbr = neighbours_if_independent(r, F)
        if nbr < 0:
            continue
        if existence_only:
            yield full ^ r
        else:
            optional = full & ~(r | b | nbr)
            for u in independent_subsets(optional, F):
                yield full ^ (r | u)

def advance(n, S, M, P, F):
    r = ((1 << n) - 1) ^ S
    assert not (M & S & (S - 1))
    row = [1 << n, 0, 0, 0, 0, 0, 0]
    for j in bits(r):
        q = P[j]
        for t in range(6):
            row[t + 1] |= q[t]
    f = F.copy()
    for i in bits(row[6]):
        f[i] |= 1 << n
    f.append(row[6])
    if S:
        M |= S ^ (1 << (S.bit_length() - 1))
    return M, P + [row], f

end = monotonic() + 220
visits = [0] * 31
cols = []
class Budget(Exception):
    pass
class Found(Exception):
    pass

def dfs(M, P, F, on_seed):
    n = len(cols)
    visits[n] += 1
    if visits[n] % 256 == 1 and monotonic() >= end:
        raise Budget
    before = visits[29] - (n == 29)
    if n == 29:
        S = next(columns(n, M, F, existence_only=True), None)
        if S is not None:
            certificate(cols + [S])
            raise Found
    else:
        preferred = seed[n] if on_seed else None
        if on_seed:
            assert neighbours_if_independent(((1 << n) - 1) ^ preferred, F) >= 0
            cols.append(preferred)
            dfs(*advance(n, preferred, M, P, F), True)
            cols.pop()
        for S in columns(n, M, F):
            if S != preferred:
                cols.append(S)
                dfs(*advance(n, S, M, P, F), False)
                cols.pop()
    if on_seed:
        print("EXHAUSTED fixed first", n, "seed columns;",
              "29-survivors:", visits[29] - before, "30-extensions: 0", flush=True)

try:
    dfs(0, [], [], True)
    print("Unrestricted tree exhausted.")
except Budget:
    print("Budget reached; unrestricted tree NOT exhausted.")
    print("Active prefix, decimal masks:", *cols)
except Found:
    print("Verified counterexample at (8,5).")
print("Visited prefixes by order 0..29:", visits[:30])
```
