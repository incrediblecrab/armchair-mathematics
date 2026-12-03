```python
from math import comb

def succeeds(j, w, A):
    h = 12 - j - w
    if h < 0 or h % 2:
        return False
    b = h // 2
    return b <= 8 - w and (-A - b) % 4 <= w

assert not succeeds(0, 0, 0)
wt = [i.bit_count() for i in range(256)]

# Encode (d,a) as 4*d+a. ok[j][s] is a 1024-bit mask of terms x
# such that a j-extra subset with sum s+x cannot be completed.
def add(x, y):
    return ((x ^ y) & ~3) | ((x + y) & 3)

ok = [None]
for j in range(1, 8):
    nib = [[sum(1 << a for a in range(4) if not succeeds(j, w, A+a))
            for w in range(9)] for A in range(4)]
    ok.append([
        sum(nib[s & 3][wt[(s >> 2) ^ d]] << (4*d) for d in range(256))
        for s in range(1024)
    ])

# Symmetry: take the lexicographically greatest tuple of encoded extras
# over all row and extra permutations. Its extras are nonincreasing.
# Where adjacent rows still have identical prefixes, their next bits
# must also be nonincreasing (otherwise swapping the rows improves it).
row_ok = [
    sum(15 << (4*d) for d in range(256) if not (eq & d & ~(d >> 1)))
    for eq in range(128)
]
at_most = [(1 << (x+1)) - 1 for x in range(1024)]
nodes = [1] + [0]*7

def search(prefix, sums, pool, eq):
    choices = pool & row_ok[eq]
    while choices:
        x = choices.bit_length() - 1
        choices ^= 1 << x
        k = len(prefix) + 1
        nodes[k] += 1
        p = prefix + (x,)
        if k == 7:
            return p
        new = tuple(add(s, x) for s in sums)
        future = pool & at_most[x]
        # Prior constraints persist. Impose exactly the new ones:
        # subsets containing x, any old subset I, and the next term.
        for I, s in enumerate(new):
            future &= ok[wt[I]+2][s]
            if not future:
                break
        if future:
            d = x >> 2
            ans = search(p, sums + new, future, eq & ~(d ^ (d >> 1)))
            if ans is not None:
                return ans
    return None

ans = search((), (0,), ok[1][0], 127)
print("prefix counts by depth 0..7:", nodes)
if ans is None:
    print("EXHAUSTED: no rank-eight witness.")
else:
    extras = [(x >> 2, x & 3) for x in ans]
    print("extras (8-bit column as integer, C4 label):", extras)
    print("rows, highest bit first:",
          ["".join(str((d >> i) & 1) for d, a in extras) for i in reversed(range(8))])
    counts = [0]*8
    for J in range(128):
        d = A = 0
        for i, (v, a) in enumerate(extras):
            if J >> i & 1:
                d ^= v
                A += a
        j, w = wt[J], wt[d]
        h = 12-j-w
        if h % 2 == 0 and 0 <= h//2 <= 8-w:
            b = h//2
            counts[j] += comb(8-w, b) * sum(
                comb(w, t) for t in range(w+1) if (A+b+t) % 4 == 0)
    # Independent indexed-subsequence DP directly on the 23 terms.
    seq = [(1 << i, a) for i in range(8) for a in (0, 1)] + extras
    dp = [{} for _ in range(13)]
    dp[0][(0, 0)] = 1
    for v, a in seq:
        for t in range(12, 0, -1):
            for (u, c), n in dp[t-1].items():
                key = (u ^ v, (c+a) % 4)
                dp[t][key] = dp[t].get(key, 0) + n
    N = dp[12].get((0, 0), 0)
    assert sum(dp[12].values()) == comb(23, 12) and N == sum(counts) == 0
    print("N12 by number of extras:", counts, "direct DP N12:", N)
```
