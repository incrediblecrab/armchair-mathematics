```python
from itertools import combinations_with_replacement
from functools import cache
from math import comb
from collections import defaultdict
import numpy as np

def katona(s, t):
    d = s - (s-t) % 2
    return (1 << (s-d)) * sum(comb(d, j) for j in range((d-t)//2 + 1))

splits = {s: katona(s, 2)*katona(35-s, 16) for s in range(2, 20)}
B = max(splits.values())
assert B == 30_066_346
print("product benchmark, attaining split sizes:", B, [s for s in splits if splits[s] == B])

def attainable(weights):
    bits = 1
    for v in weights:
        bits |= bits << v
    return bits

@cache
def tails(m):
    return [sum(comb(m, j) for j in range(k, m+1)) for k in range(m+2)]

def vote(m, labels, t):
    bulk = (4,)*m
    weights = sorted(bulk + labels + (0,)*(30-m), reverse=True)
    H, rest = sum(weights[:t-1]), weights[t-1:]
    R = sum(rest)
    s = (attainable(rest) & ((1 << (R//2+1))-1)).bit_length()-1
    Q = H + s + 1
    scores = [sum(v for i, v in enumerate(labels) if mask >> i & 1) for mask in range(32)]

    def cut(quota, score):
        return min(m+1, max(0, (quota-score+3)//4))

    cuts = [cut(Q, z) for z in scores]
    counts = [tails(m)[k] for k in cuts]
    relaxed = any(cut(H+R//2+1, z) != k for z, k in zip(scores, cuts))
    piv = 0
    for i, v in enumerate(labels):
        others = attainable(bulk + labels[:i] + labels[i+1:])
        if (others >> (Q-v)) & ((1 << v)-1):
            piv |= 1 << i
        assert bool(piv & (1 << i)) == any(counts[m1] != counts[m1 ^ (1 << i)] for m1 in range(32))
    return counts, piv, relaxed, (H, R, s, Q), cuts

inc = list(combinations_with_replacement(range(5), 5))
dec = [w[::-1] for w in inc]
pop = np.array([s.bit_count() for s in range(32)])
hist = [[0, 0, 0, -1] for _ in range(6)]
relief = [[0, -1] for _ in range(4)]
by_x = []
best = -1

for x in range(31):
    A = [vote(x, a, 2) for a in dec]
    D = [vote(30-x, b, 16) for b in inc]
    left = np.array([v[0] for v in A], dtype=np.int64)
    right = np.array([v[0][::-1] for v in D], dtype=np.int64)  # omitted mask = 31 - included mask
    counts = left @ right.T
    shared = pop[np.bitwise_and.outer([v[1] for v in A], [v[1] for v in D])]
    for k in range(6):
        group = counts[shared == k]
        if group.size:
            row = hist[k]
            row[0] += group.size
            row[1] += int(np.count_nonzero(group > B))
            row[2] += int(np.count_nonzero(group == B))
            row[3] = max(row[3], int(group.max()))
    flags = (np.array([int(v[2]) for v in A])[:, None]
             + 2*np.array([int(v[2]) for v in D])[None, :])
    for flag in range(4):
        group = counts[(shared > 0) & (flags == flag)]
        if group.size:
            relief[flag][0] += group.size
            relief[flag][1] = max(relief[flag][1], int(group.max()))
    eligible = np.where(shared > 0, counts, -1)
    i, j = np.unravel_index(eligible.argmax(), eligible.shape)
    value = int(eligible[i, j])
    by_x.append(value-B if value >= 0 else None)
    if value > best:
        best = value
        winner = (x, dec[i], inc[j], A[i], D[j])

assert sum(r[0] for r in hist) == 31*126**2
print("by number of genuinely shared labels (k, profiles, wins, ties, best gap):",
      [(k, n, w, t, v-B if n else None) for k, (n,w,t,v) in enumerate(hist)])
print("genuinely shared profiles by effective quota relaxation (0=neither, 1=A, 2=B, 3=both):",
      [(f, n, v-B if n else None) for f, (n,v) in enumerate(relief)])
print("best genuinely shared gap by x=0..30:", by_x)

x, a, b, A, D = winner
y = 30-x
ca, pa, _, cert_a, ka = A
cb, pb, _, cert_b, kb = D
terms = [ca[m]*cb[31^m] for m in range(32)]
assert sum(terms) == best
print("best shared count, signed gap, x, label pairs:", best, best-B, x, list(zip(a,b)))
print("(H,R,s,Q) each; pivotal masks (bit 0 = first label):", cert_a, cert_b, pa, pb)
print("32 counts by increasing included mask:", terms)

feasible = [m for m in range(32) if terms[m]]
mi = min((m & n).bit_count() + max(0, ka[m]+ka[n]-x) for m in feasible for n in feasible)
mo = min((31^(m|n)).bit_count() + max(0, kb[31^m]+kb[31^n]-y) for m in feasible for n in feasible)
assert mi >= 2 and mo >= 16
print("exact minimum common inclusions and omissions:", mi, mo)

coeff = {(0,0): 1}
for u, v in [(4,0)]*x + [(0,4)]*y + list(zip(a,b)):
    nxt = defaultdict(int)
    for (i,j), c in coeff.items():
        nxt[i+u,j] += c
        nxt[i,j+v] += c
    coeff = nxt
check = sum(c for (i,j), c in coeff.items() if i >= cert_a[3] and j >= cert_b[3])
assert sum(coeff.values()) == 2**35 and check == best
print("independent generating-function count:", check)
```
