```python
from itertools import product
from math import gcd, isqrt

S = (2, 3, 5, 7, 11, 13, 17)
cap = 2**72  # Bound on each individual prime power, not on the triple height.

def smooth(n):
    assert n > 0
    for p in S:
        while n % p == 0:
            n //= p
    return n == 1

def bounded(n):
    for p in S:
        h = 1
        while n % p == 0:
            n //= p
            h *= p
        if h > cap:
            return False
    return n == 1

def powers(l, m):
    out = [(1, 1, 1)]
    h = l
    while h <= m:
        out.append((h % m, h, 1))
        out.append((pow(h, -1, m), 1, h))
        h *= l
    return out

def half(rows, m):
    for r, a, b in rows[0]:
        for s, c, d in rows[1]:
            rs, ac, bd = r*s % m, a*c, b*d
            for z, f, g in rows[2]:
                yield rs*z % m, ac*f, bd*g

# For a largest prime-power block m=p^e, the two terms not divisible
# by p are congruent up to sign modulo m. Split their ratio into 3+3
# signed prime powers and join the halves on these two congruences.
triples = set()
for p in S:
    m = p
    while m <= cap:
        rows = [powers(l, m) for l in S if l != p]
        left = [rows[k] for k in (0, 4, 5)]
        right = [rows[k] for k in (1, 2, 3)]
        table = {}
        for r, a, b in half(left, m):
            table.setdefault(r, []).append((a, b))
        for r, c, d in half(right, m):
            for sign, key in ((1, r), (-1, m-r)):
                for a, b in table.get(key, ()):
                    x, y = a*d, b*c
                    if x > y:
                        continue
                    w = y - sign*x
                    if not w or w % m or not bounded(w):
                        continue
                    t = tuple(sorted((x, y, w)))
                    assert t[0] + t[1] == t[2] and gcd(t[0], t[1]) == 1
                    triples.add(t)
        m *= p
    print("finished prime", p, "cumulative triples", len(triples), flush=True)

ratios = sorted({(x, z) for a, b, z in triples for x in (a, b)})
print("cap", cap, "unordered triples", len(triples), "oriented ratios", len(ratios),
      "largest denominator and its triples", max(z for _, z in ratios),
      [t for t in sorted(triples) if t[2] == max(z for _, z in ratios)])

def recover(i, j, u, v):
    E, F = j*u-i*v, i*v*v-j*u*u
    if min(E, F) <= 0:
        return None
    h, k = 4*E*u*v*(v-u), F*F
    g = gcd(h, k)
    c, d = h//g, k//g
    if isqrt(d)**2 != d or not smooth(c):
        return None
    assert all(isqrt(d+s*c)**2 == d+s*c for s in (i, j))
    return c, d

assert (5, 9) in ratios and recover(1, 3, 5, 9) == (120, 1)
print("control", recover(1, 3, 5, 9))

def square(x):
    return x >= 0 and isqrt(x)**2 == x

for N, J, cutoff in ((57, 9, 10**17), (222, 18, 10**14)):
    benchmark = [k for k in range(N) if square(1+24*k)]
    seeds = {}
    occurrences = 0
    for j in range(2, J+1):
        for i in range(1, j):
            for u, v in ratios:
                cd = recover(i, j, u, v)
                if cd is not None:
                    occurrences += 1
                    # Smallest j includes every start admitted by a later j.
                    seeds.setdefault(cd, (i, j, u, v))
    best, witness, placements, above = -1, None, 0, 0
    for (c, d), (i, j, u, v) in seeds.items():
        if c <= cutoff:
            continue
        above += 1
        T = N-1-j
        hit = {k for k in range(-T, N) if square(d+k*c)}
        count = sum(k >= 0 for k in hit)
        for t in range(T+1):
            if t:
                count += int(-t in hit) - int(N-t in hit)
            if count > best:
                best = count
                witness = (d-t*c, c, i, j, u, v, t,
                           [k+t for k in sorted(hit) if -t <= k < N-t])
        placements += T+1
    print("N", N, "benchmark", benchmark, "seed occurrences", occurrences,
          "distinct (c,d)", len(seeds), "max c", max(c for c,d in seeds),
          "above cutoff", above, "placements", placements,
          "tail best", best if above else None, "witness", witness, flush=True)
```
