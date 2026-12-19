```python
from collections import Counter, deque
from fractions import Fraction
from math import comb

def basis(rows):
    pivots = {}
    for x in rows:
        while x:
            j = x.bit_length() - 1
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return [pivots[j] for j in sorted(pivots)]

def words(rows):
    out = [0]
    for r in rows:
        out += [x ^ r for x in out]
    return out

for p in (7, 23, 31, 47):
    ones = (1 << p) - 1
    residues = sum(1 << j for j in {i*i % p for i in range(1, p)})
    shifts = [((residues << i) & ones) | (residues >> (p-i)) for i in range(p)]
    Q = basis(shifts)
    C = basis(x ^ shifts[0] for x in shifts)
    assert len(Q) == (p+1)//2 and len(C) == (p-1)//2
    assert all((q & c).bit_count() % 2 == 0 for q in Q for c in C)
    assert len(basis(C + [ones])) == len(Q) == len(basis(Q + [ones]))

    m = len(Q)//2
    lo, hi = words(Q[:m]), words(Q[m:])
    weights = Counter((x ^ y).bit_count() for x in lo for y in hi)
    s = min(w for w in weights if w)
    t = (s-1)//2
    volume = sum(comb(p, j) for j in range(t+1))
    print(f"p={p} dim(Q)={len(Q)} s={s} A_s={weights[s]} "
          f"ball({t})={volume} required={1 << len(C)}", flush=True)

    if p > 31:
        continue
    # Syndromes against a basis of Q label cosets of C = Q-perp.
    steps = [sum(((q >> j) & 1) << h for h, q in enumerate(Q)) for j in range(p)]
    assert len(set(steps)) == p and 0 not in steps
    anti = sum((q.bit_count() % 2) << h for h, q in enumerate(Q))
    dist = [-1] * (1 << len(Q))
    dist[0] = 0
    queue = deque([0])
    while queue:
        x = queue.popleft()
        for g in steps:
            y = x ^ g
            if dist[y] == -1:
                dist[y] = dist[x] + 1
                queue.append(y)
    assert min(dist) == 0
    d = max(dist)
    profiles = [{} for _ in range(d+1)]
    for x, i in enumerate(dist):
        counts = Counter(dist[x ^ g] - i for g in steps)
        profile = (counts[-1], counts[0], counts[1])
        profiles[i].setdefault(profile, x)
    folded_radius = max(min(i, dist[x ^ anti]) for x, i in enumerate(dist))
    print("  shells:", tuple(Counter(dist)[i] for i in range(d+1)),
          "distance(ones,C):", dist[anti], "covering radius(Q):", folded_radius)
    bad = next((i for i, row in enumerate(profiles) if len(row) != 1), None)
    if bad is not None:
        for profile, x in list(profiles[bad].items())[:2]:
            support = []
            while dist[x]:
                j = next(j for j, g in enumerate(steps) if dist[x ^ g] == dist[x]-1)
                support.append(j)
                x ^= steps[j]
            print("  non-DR certificate: shell", bad, "support", sorted(support),
                  "(c,a,b)", profile)
        continue

    rows = [next(iter(row)) for row in profiles]
    assert all(i + dist[x ^ anti] == d for x, i in enumerate(dist))
    theta = p - 2*s
    u = [Fraction(1), Fraction(theta, p)]
    for i in range(1, d):
        c, a, b = rows[i]
        u.append(((theta-a)*u[i] - c*u[i-1])/b)
    c, a, b = rows[d]
    assert c*u[-2] + a*u[-1] == theta*u[-1]
    scores = {i: i*i*(1-u[1])/(1-u[i]) for i in range(d//2+1, d+1)}
    print("  (c,a,b):", rows, "theta1:", theta)
    print("  cosines:", ", ".join(map(str, u)))
    print("  eligible scores:", ", ".join(f"R{i}={r}" for i, r in scores.items()))
    print("  maximizers:", [i for i, r in scores.items() if r == max(scores.values())],
          "X:", (u[-2]-u[-1])/(1-u[-1]), "Y:", (u[-3]-u[-2])/(1-u[-1]))
```
