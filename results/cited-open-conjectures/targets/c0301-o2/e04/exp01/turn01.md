```python
from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement, product

N, M, K = 48, 16, 3

# Pack polynomials into integers. At each retained degree, even an
# unrestricted array has at most the five-coloured partition count.
bound = [1] + [0] * N
for i in range(1, N + 1):
    for _ in range(5):
        for d in range(i, N + 1):
            bound[d] += bound[d - i]
bits = max(bound).bit_length()
digit = (1 << bits) - 1
mask = (1 << (bits * (N + 1))) - 1

states = [list(combinations_with_replacement(range(K + 1), h))
          for h in range(10)]

# Zero-based row j on diagonal t has size i=2t-j. Its predecessors
# are row j-1 on the current and previous diagonals. Only the first
# eight loads survive to the next diagonal; row nine has no successors.
@cache
def transitions(old, height):
    previous = (0,) + old + (0,) * (height - 1 - len(old))
    out = []
    for loads in states[height]:
        freq = tuple(x - max(previous[j], loads[j - 1] if j else 0)
                     for j, x in enumerate(loads))
        if min(freq) >= 0:
            out.append((loads[:8], freq))
    return out

# All cells on diagonals t>=5 have positive size, so the suffix
# transfer is independent of the boundary. No size <=48 occurs past t=28.
edges = {
    s: [(v, sum(f), sum(j * x for j, x in enumerate(f)))
        for v, f in transitions(s, 9)]
    for s in states[8]
}
suffix = dict.fromkeys(states[8], 1)
for t in range((N + 8) // 2, 4, -1):
    new = {}
    for s, moves in edges.items():
        p = 0
        for v, total, offset in moves:
            w = 2 * t * total - offset
            if w <= N:
                p += suffix[v] << (bits * w)
        new[s] = p & mask
    suffix = new

@cache
def boundary_moves(t, old, at_zero, at_minus_one):
    h = min(9, 2 * t + 2)
    return [(v, sum((2 * t - j) * f[j] for j in range(2 * t)))
            for v, f in transitions(old, h)
            if f[2 * t] == at_zero
            and (2 * t + 1 >= h or f[2 * t + 1] == at_minus_one)]

def array_counts(k):
    prefix = {(): 1}
    for t in range(5):
        at_zero = k[0] if t == 0 else k[5] if t == 4 else 0
        at_minus_one = k[t + 1] if t < 4 else None
        new = defaultdict(int)
        for s, p in prefix.items():
            for v, w in boundary_moves(t, s, at_zero, at_minus_one):
                new[v] += p << (bits * w)
        prefix = {s: p & mask for s, p in new.items() if p & mask}
    result = sum(p * suffix[s] for s, p in prefix.items()) & mask
    return tuple((result >> (bits * d)) & digit for d in range(N + 1))

def rhs_counts(k):
    p = [1] + [0] * N
    for r in range(1, N + 1):
        for _ in range(4 + int(r % 2 == 0)):
            for d in range(r, N + 1):
                p[d] += p[d - r]

    def numerator_factor(r):
        for d in range(N, r - 1, -1):
            p[d] -= p[d - r]

    for r in range(M, N + 1, M):
        for _ in range(5):
            numerator_factor(r)
    lam = [sum(k[i:]) for i in range(6)]
    for i in range(1, 6):
        for j in range(i + 1, 6):
            for a in (lam[i] - lam[j] - i + j,
                      lam[i] + lam[j] + 11 - i - j):
                assert 0 < a < M
                for start in (a, M - a):
                    for r in range(start, N + 1, M):
                        numerator_factor(r)
    return tuple(p)

def array_euler(c):
    assert c[0] == 1
    b, e = [0] * (N + 1), [0] * (N + 1)
    for m in range(1, N + 1):
        b[m] = m * c[m] - sum(b[j] * c[m - j] for j in range(1, m))
        v = b[m] - sum(j * e[j] for j in range(1, m) if m % j == 0)
        e[m], rem = divmod(v, m)
        assert rem == 0
    return tuple(e)

boundaries = [k for k in product(range(4), repeat=6) if sum(k) == K]
coeff_bad, period_bad, results = [], [], {}
for k in boundaries:
    c = array_counts(k)
    e = array_euler(c)
    rhs = rhs_counts(k)
    assert c[0] == rhs[0] == 1
    coeff_bad.extend((d, k, c[d], rhs[d]) for d in range(1, N + 1)
                     if c[d] != rhs[d])
    period_bad.extend((r + M, k, r, e[r], e[r + M]) for r in range(1, 33)
                      if e[r] != e[r + M])
    results[k] = c, e

print("Ordered boundaries:", len(results),
      "reversal classes:", sum(k <= k[::-1] for k in results))
print("Coefficient failures / positive-weight checks:", len(coeff_bad), "/", len(results) * N)
print("Period failures / shift checks:", len(period_bad), "/", len(results) * 32)
if coeff_bad:
    print("First coefficient failure (weight,boundary,array,RHS):", min(coeff_bad))
if period_bad:
    print("First period failure (weight,boundary,r,e_r,e_(r+16)):", min(period_bad))
print("Distinct first Euler blocks:", len({e[1:17] for c, e in results.values()}))
print("Reversal disagreements:", sum(results[k] != results[k[::-1]] for k in results))
samples = [(0, 2, 1, 0, 0, 0), (0, 2, 0, 1, 0, 0), (0, 2, 0, 0, 1, 0)]
for k in samples:
    c, e = results[k]
    print(k, "counts at 16,32,48:", c[16::16], "Euler block:", e[1:17])
for k in samples[1:]:
    a, b = results[samples[0]][0], results[k][0]
    print("Adjacent vs", k, "first difference (weight,counts):",
          next(((d, a[d], b[d]) for d in range(N + 1) if a[d] != b[d]), None))
```
