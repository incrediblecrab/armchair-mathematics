```python
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import ceil, comb, floor

# Bit j selects depth-4 leaf (j//8, three-bit binary expansion of j%8).
# Each entry maps a representative mask to its number of labeled realizations.
branches = {0: 1, 1: 1}
for width in (1, 2, 4):
    branches = {
        a | (b << width): branches[a] * branches[b] * (1 if a == b else 2)
        for a, b in combinations_with_replacement(sorted(branches), 2)
    }
assert len(branches) == 21 and sum(branches.values()) == 256

def parents(mask):
    return ([-1, 0, 0, 0] + [v for v in range(1, 22) for _ in range(2)]
            + [22+j for j in range(24) if mask >> j & 1 for _ in range(2)])

def unrooted_key(p):
    adj = [[] for _ in p]
    for v in range(1, len(p)):
        adj[p[v]].append(v)
        adj[v].append(p[v])
    degree = list(map(len, adj))
    tips = [v for v, d in enumerate(degree) if d == 1]
    left = len(p)
    while left > 2:
        left -= len(tips)
        new = []
        for u in tips:
            for v in adj[u]:
                degree[v] -= 1
                if degree[v] == 1:
                    new.append(v)
        tips = new
    def rooted(v, prev):
        return tuple(sorted(rooted(w, v) for w in adj[v] if w != prev))
    return min(rooted(v, -1) for v in tips)

def Dx(p, x):
    # At the root each edge contributes its subtree mass. Crossing that
    # edge toward the subtree shortens distances inside and lengthens the rest.
    s = x.copy()
    for v in range(len(p)-1, 0, -1):
        s[p[v]] += s[v]
    y = [sum(s[1:])]
    for v in range(1, len(p)):
        y.append(y[p[v]] + s[0] - 2*s[v])
    return y

def bounds(p, t):
    x = [1] * len(p)
    for _ in range(t):
        x = Dx(p, x)
    ratios = [Fraction(a, b) for a, b in zip(Dx(p, x), x)]
    return min(ratios), max(ratios)

def addresses(mask):
    return [(j//8, f"{j%8:03b}") for j in range(24) if mask >> j & 1]

t = 16
C = [parents((1 << k)-1) for k in range(25)]
keys = list(map(unrooted_key, C))
cb = [bounds(p, t) for p in C]
counts, copies, mass = Counter(), Counter(), Counter()
rows = []
for a, b, c in combinations_with_replacement(sorted(branches), 3):
    mask = a | (b << 8) | (c << 16)
    k = mask.bit_count()
    counts[k] += 1
    permutations = 1 if a == c else 3 if a == b or b == c else 6
    mass[k] += permutations * branches[a] * branches[b] * branches[c]
    p = parents(mask)
    assert len(p) == 46 + 2*k
    if unrooted_key(p) == keys[k]:
        copies[k] += 1
        continue
    L, U = bounds(p, t)
    Lc, Uc = cb[k]
    rows.append((L-Uc, U-Lc, k, mask))

assert sum(counts.values()) == 1771
assert all(mass[k] == comb(24, k) and copies[k] >= 1 for k in range(25))
print("k=0..24 rooted counts:", [counts[k] for k in range(25)])
print("k=0..24 unrooted copies of C skipped:", [copies[k] for k in range(25)])
print("strictly above C / below C / unresolved:",
      sum(lo > 0 for lo, hi, k, m in rows),
      sum(hi < 0 for lo, hi, k, m in rows),
      sum(lo <= 0 <= hi for lo, hi, k, m in rows))

scale = 10**6
def outward(lo, hi):
    return floor(scale*lo), ceil(scale*hi)

print("global minimum of rho(T)-rho(C), outward interval in millionths:",
      outward(min(r[0] for r in rows), min(r[1] for r in rows)))
best = min(rows, key=lambda r: r[1])
lo, hi, k, m = best
print("smallest upper endpoint: k, addresses, gap interval in millionths:",
      k, addresses(m), outward(lo, hi))
print("other representatives whose gap intervals reach that upper endpoint:",
      sum(r[0] <= hi for r in rows if r != best))
p = parents(m)
for s in range(t+1):
    L, U = bounds(p, s)
    Lc, Uc = bounds(C[k], s)
    if L > Uc or U < Lc:
        print("first separating t for this pair:", s,
              "C interval:", str(Lc), str(Uc), "T interval:", str(L), str(U))
        break
for lo, hi, k, m in rows:
    if hi < 0:
        print("COUNTEREXAMPLE:", k, addresses(m), "t =", t,
              "U(T) =", str(bounds(parents(m), t)[1]), "L(C) =", str(cb[k][0]))
        break
pending = [(k, m) for lo, hi, k, m in rows if lo <= 0 <= hi]
if pending:
    print("unresolved (k, mask):", pending)
```
