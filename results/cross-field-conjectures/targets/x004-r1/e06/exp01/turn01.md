```python
from itertools import combinations
from random import Random
from collections import Counter

m = 12
samples = 32768
rng = Random(3151206)
identity = tuple(1 << i for i in range(m))

def swap(p, j):
    return p[:j] + (p[j+1], p[j]) + p[j+2:]

rows = (identity,) + tuple(swap(identity, j) for j in range(m-1))

# Encode a bundle indicator in base 16. A sum of at most four signed
# bundle differences is zero here iff it is zero item by item.
enc = [0] * (1 << m)
for mask in range(1, 1 << m):
    bit = mask & -mask
    enc[mask] = enc[mask ^ bit] + (1 << (4 * (bit.bit_length()-1)))

def rr(first, second):
    used = won = i = j = 0
    for _ in range(m//2):
        while first[i] & used:
            i += 1
        x = first[i]
        used |= x
        won |= x
        i += 1
        while second[j] & used:
            j += 1
        used |= second[j]
        j += 1
    return enc[won]

stats = {(a, case): Counter() for a in (1, 2) for case in ("same", "commuting")}
examples = {}

def test(a, M):
    # A has two reports (rows); B has intermediate report M in row 0.
    # X is always agent 1's bundle. Negating all of one mover's gains
    # does not change any zero-sum obstruction tested below.
    def X(row, col):
        return rr(row, col) if a == 1 else rr(col, row)

    cols = tuple(swap(M, j) for j in range(m-1))
    xm = X(identity, M)
    xp = [X(identity, c) for c in cols]
    live = [j for j in range(m-1) if xp[j] != xm]
    if len(live) < 2:
        return
    for h, row in enumerate(rows[1:]):
        y = {j: X(row, cols[j]) for j in live}
        endpoints = [j for j in live if y[j] != xp[j]]
        if len(endpoints) < 2:
            continue
        ym = X(row, M)
        for j, k in combinations(endpoints, 2):
            # P=M^j and Q=M^k. Reflection reverses all six signs;
            # both directions pass or fail these strict-gain obstructions together.
            for case in ("same", "commuting"):
                if case == "commuting" and k-j == 1:
                    continue
                yn = ym if case == "same" else X(row, swap(cols[j], k))
                if yn == y[j] or yn == y[k]:
                    continue
                s = stats[a, case]
                s["six_changed"] += 1
                if y[k]-xp[k] == y[j]-xp[j]:
                    s["A_opposites"] += 1
                    continue
                d = (xm-xp[j], xp[k]-xm, yn-y[k], y[j]-yn)
                if any(d[t] == -d[u] for t, u in combinations(range(4), 2)):
                    s["B_opposites"] += 1
                    continue
                total = sum(d)
                if total == 0 or total in d:
                    s["B_zero_subset_3_or_4"] += 1
                    continue
                s["survive"] += 1
                key = (a, case)
                if len(examples.setdefault(key, [])) < 3:
                    examples[key].append(dict(
                        M=tuple(x.bit_length() for x in M),
                        row_cut=h+1, P_cut=j+1, Q_cut=k+1,
                        bundles=tuple(tuple(i+1 for i in range(m) if z & (1 << (4*i)))
                                      for z in (xp[j], xm, xp[k], y[k], yn, y[j]))))

for _ in range(samples):
    M = tuple(rng.sample(identity, m))
    test(1, M)
    test(2, M)

print("m", m, "sampled intermediate reports", samples, "seed", 3151206)
for key, s in stats.items():
    assert s["six_changed"] == sum(s[k] for k in (
        "A_opposites", "B_opposites", "B_zero_subset_3_or_4", "survive"))
    print("two-move agent, intermediates:", key, dict(s))
    for ex in examples.get(key, ()):
        print("unfiltered for truth and best responses:", ex)
```
