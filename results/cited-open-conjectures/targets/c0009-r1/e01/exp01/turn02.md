```python
from itertools import combinations

# Keep the same (7,6,7) construction, but allow every subset of the
# 12 offsets on each interface. Bit t represents the whole coloring (s,t).
M = 1 << 12
ALL = (1 << M) - 1
tblue = [sum(1 << t for t in range(M) if t & (1 << k)) for k in range(12)]

# If Y is the blue B-neighborhood of A_x, ac[Y][z] is the bitset
# of T parameters for which the common-neighbor rule makes A_x C_z red.
ac = [[0] * 7 for _ in range(64)]
for Y in range(1, 64):
    bit = Y & -Y
    y = bit.bit_length() - 1
    for z in range(7):
        ac[Y][z] = ac[Y ^ bit][z] | tblue[z-y+5]

runs = [(m & ~(m << 1)).bit_count() for m in range(M)]
limits = [sum(1 << t for t in range(M) if runs[t] <= r) for r in (1, 2)]
hist = [0] * 21
restricted = [[0] * 21 for _ in limits]
example = {}

for s in range(M):
    Y = [sum(1 << y for y in range(6) if s & (1 << (y-x+6))) for x in range(7)]
    low = [[0, ALL] + [0]*19 for _ in range(20)]
    high = [[0, ALL] + [0]*19 for _ in range(20)]
    for d in range(1, 20):
        for i in range(20-d):
            j = i+d
            if i < 7 <= j < 13:
                red = 0 if Y[i] & (1 << (j-7)) else ALL
            elif 7 <= i < 13 <= j:
                red = ALL ^ tblue[(j-13)-(i-7)+5]
            elif i < 7 and j >= 13:
                red = ac[Y[i]][j-13]
            else:
                red = ALL
            if not red:
                continue
            l, h = low[i], high[j]
            # Descending order prevents using this edge twice. At fixed
            # span d each low endpoint and each high endpoint occurs once.
            for k in range(d+1, 1, -1):
                l[k] |= red & h[k-1]
                h[k] |= red & l[k-1]

    exists = [0] * 22
    for row in low + high:
        for k in range(1, 21):
            exists[k] |= row[k]
    for k in range(1, 21):
        assert not (exists[k+1] & ~exists[k])
        exact = exists[k] & ~exists[k+1]
        if exact:
            hist[k] += exact.bit_count()
            if k not in example:
                example[k] = (s, (exact & -exact).bit_length()-1)
            for r in (1, 2):
                if runs[s] <= r:
                    restricted[r-1][k] += (exact & limits[r-1]).bit_count()

assert sum(hist) == M*M
for r, h in enumerate(restricted, 1):
    assert (sum(h), sum(h[:10]), h[10]) == ((79 if r == 1 else 794)**2, 0, 1)
print("All offset subsets:", sum(hist), "pairs; histogram of longest red order:",
      {k:n for k,n in enumerate(hist) if n})
best = min(example)
s, t = example[best]
S = {k-6 for k in range(12) if s & (1 << k)}
T = {k-5 for k in range(12) if t & (1 << k)}
print("Minimum:", best, "attained by", hist[best], "pairs; example S =", sorted(S),
      "T =", sorted(T))

def red(i, j):
    i, j = sorted((i, j))
    if i < 7 <= j < 13:
        return j-7-i not in S
    if 7 <= i < 13 <= j:
        return (j-13)-(i-7) not in T
    if i < 7 and j >= 13:
        return any(y-i in S and j-13-y in T for y in range(6))
    return i != j

R = [[red(i,j) for j in range(20)] for i in range(20)]
triangles = sum(not (R[i][j] or R[i][k] or R[j][k])
                for i,j,k in combinations(range(20), 3))
print("Blue triangles:", triangles)
assert triangles == 0
for k in sorted({9, best, best+1}):
    p = [i//2 if i%2 == 0 else k-1-i//2 for i in range(k)]
    counts = []
    for order in (p, [k-1-v for v in p]):
        edges = list(zip(order, order[1:]))
        counts.append(sum(all(R[X[u]][X[v]] for u,v in edges)
                          for X in combinations(range(20), k)))
    print("Order", k, "direct (identity, reflection) embedding counts:", counts)
    assert any(counts) == (k <= best)
```
