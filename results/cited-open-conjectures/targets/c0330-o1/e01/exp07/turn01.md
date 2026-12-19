```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from math import comb

def vertices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def build(cells):
    A, blocks = [], []
    for r, c, parts in cells:
        groups = []
        for size in parts:
            off = len(A)
            g = ((1 << size) - 1) << off
            A.extend(g ^ (1 << v) for v in range(off, off + size))
            groups.append(g)
        block = sum(groups)
        for i, j, _, old in blocks:
            if i != r and j != c:
                for v in vertices(old):
                    A[v] |= block
                for v in vertices(block):
                    A[v] |= old
        blocks.append((r, c, groups, block))
    return A, blocks

def center_test(cells, s, expected_edges):
    G, blocks = build(cells)
    n = len(G)
    assert sum(x.bit_count() for x in G) == 2 * expected_edges
    rows = {}
    for r, c, groups, _ in blocks:
        rows.setdefault(r, []).append((c, groups))
    rows = list(rows.values())
    diagonal = len({c for row in rows for c, _ in row}) == len(blocks) == len(rows)

    @lru_cache(maxsize=32768)
    def L(U):
        if diagonal:
            return sum(max((U & g).bit_count() for g in groups)
                       for row in rows for _, groups in row)
        dp = {0: 0}
        for row in rows:
            new = dp.copy()
            for c, groups in row:
                b = 1 << c
                w = max((U & g).bit_count() for g in groups)
                if w:
                    for mask, a in dp.items():
                        if not mask & b:
                            new[mask | b] = max(new.get(mask | b, 0), a + w)
            dp = new
        return max(dp.values())

    def has(A, x=-1, y=-1):
        extra = 0 if x < 0 else (1 << x) | (1 << y)
        seen = set()
        for b in range(n):
            for c in vertices(A[b] >> (b+1)):
                c += b+1
                mid = A[b] & A[c]
                if mid.bit_count() < s:
                    continue
                for a in vertices(A[b] ^ (1 << c)):
                    three = mid & A[a]
                    if three.bit_count() < s:
                        continue
                    for d in vertices(A[c] & ~((1 << a) | (1 << b))):
                        U = three & A[d]
                        if U.bit_count() < s or U in seen:
                            continue
                        seen.add(U)
                        if L(U) >= s:
                            return True
                        if extra and U & extra == extra and 2 + L(U & G[x] & G[y]) >= s:
                            return True
        return False

    if has(G):
        return "already_contains"
    for x, y in combinations(range(n), 2):
        if G[x] >> y & 1:
            continue
        A = G.copy()
        A[x] |= 1 << y
        A[y] |= 1 << x
        if not has(A, x, y):
            return "free_not_saturated"
    return "SATURATED"

@lru_cache(None)
def ms(n, q):
    return tuple(m for m in range(5, n-3, 2) if 2*q > (m+1)*(m-3))

def record(st, n, q, cap, mkcells):
    st["arrays"] += 1
    below = ms(n, q)
    st["below_bound_pairs"] += len(below)
    for m in below:
        s = n-m
        if s > cap:
            continue
        st["pass_common_clique"] += 1
        cells = mkcells()
        result = center_test(cells, s, comb(n,2)-q)
        st[result] += 1
        if result == "SATURATED":
            print("CANDIDATE", n, s, m, comb(n,2)-q, "cells", cells, flush=True)

# Positive and negative controls at s=4,m=5. The first is the standard
# join with K3 + K2, the second removes one edge of the K3.
assert center_test([(0,0,(4,)), (1,1,(3,2))], 4, 30) == "SATURATED"
assert center_test([(0,0,(4,)), (1,1,(2,2,1))], 4, 28) == "free_not_saturated"

# Pure diagonal banks: all multisets up to total order 24. A bank is
# either two disjoint cliques of orders 1..5 or an independent 2..12-set.
types = sorted({(a,b) for a in range(1,6) for b in range(1,a+1)}
               | {(1,)*j for j in range(2,13)}, key=lambda p:(sum(p),p))
info = [(sum(p), comb(sum(p),2)-sum(comb(a,2) for a in p), max(p)) for p in types]
bankstats = Counter()
def banks(start=0, seq=(), n=0, q=0, W=0, heavy=0):
    if n >= 9:
        record(bankstats, n, q, W-heavy,
               lambda: [(i,i,types[j]) for i,j in enumerate(seq)])
    for j in range(start,len(types)):
        t, d, w = info[j]
        if n+t > 24:
            break
        banks(j, seq+(j,), n+t, q+d, W+w, max(heavy,w))
banks()
print("DIAGONAL", dict(bankstats), flush=True)

# Every 3x3 array over this alphabet, modulo permutations of rows and
# columns (transposition is not quotiented). A row conflict leaves only
# one column available to the common clique; a column conflict is dual.
parts = [(), (1,), (1,1), (2,), (2,1), (4,)]
T = [sum(p) for p in parts]
W = [max(p,default=0) for p in parts]
gap = [comb(t,2)-sum(comb(w,2) for w in p) for t,p in zip(T,parts)]
RR = list(product(range(len(parts)), repeat=3))
P = list(permutations(range(3)))
trans = {r: [tuple(r[j] for j in p) for p in P] for r in RR}
rst = Counter()
for rows in combinations_with_replacement(RR, 3):
    a,b,c = rows
    if not a[0] <= a[1] <= a[2]:
        continue
    if any(tuple(sorted((trans[a][j],trans[b][j],trans[c][j]))) < rows for j in range(1,6)):
        continue
    h = a+b+c
    t = [T[i] for i in h]
    n = sum(t)
    if n < 9:
        continue
    w = [W[i] for i in h]
    q = sum(gap[i] for i in h)
    cap = n
    for i, j in combinations(range(9),2):
        if not t[i] or not t[j]:
            continue
        ri,ci = divmod(i,3)
        rj,cj = divmod(j,3)
        if ri == rj:
            q += t[i]*t[j]
            col = 3-ci-cj
            cap = min(cap,max(w[3*r+col] for r in range(3) if r != ri))
        elif ci == cj:
            q += t[i]*t[j]
            row = 3-ri-rj
            cap = min(cap,max(w[3*row+d] for d in range(3) if d != ci))
    if cap >= 4:
        for i, typ in enumerate(h):
            if not gap[typ]:
                continue
            r,col = divmod(i,3)
            u,v = [j for j in range(3) if j!=r]
            d,f = [j for j in range(3) if j!=col]
            cap = min(cap,max(w[3*u+d]+w[3*v+f], w[3*u+f]+w[3*v+d]))
    record(rst, n, q, cap, lambda:[(*divmod(i,3),parts[j]) for i,j in enumerate(h) if t[i]])
print("ROOK_3x3",dict(rst),flush=True)
```
