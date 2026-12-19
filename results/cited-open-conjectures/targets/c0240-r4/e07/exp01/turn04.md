```python
from collections import Counter
from itertools import combinations
from math import comb
from random import Random

# Test the neighborhood hypothesis on the remaining prime-order bases with
# |H\B|=6. By the agreement-compression identity from turn 2, the optimum
# score is 2^|B| * alpha - 2^m. A bound alpha <= 64 therefore settles ALL I.
#
# If no nonzero displacement occurs three times in D=H\B, every pair hole
# has at most two witnesses, covered by the one/two-witness obstruction.
# With no pair hole, translating an active singleton to zero gives at most
# 1+|D-D| <= 32 holes. Otherwise normalize a repeated displacement to 1;
# then D has at most three circular runs. Enumerate all such shapes.

def bits(x):
    while x:
        z = x & -x
        yield z.bit_length() - 1
        x ^= z

def mask(xs):
    return sum(1 << x for x in xs)

def compositions(n, k):
    for cuts in combinations(range(1, n), k - 1):
        stops = (0,) + cuts + (n,)
        yield tuple(b-a for a,b in zip(stops, stops[1:]))

def normalized_shapes(p):
    for k in range(1, min(3, p-6)+1):
        gaps = list(compositions(p-6, k))
        for runs in compositions(6, k):
            for gap in gaps:
                pos, D = 0, 0
                for length, space in zip(runs, gap):
                    D |= ((1 << length)-1) << pos
                    pos += length + space
                yield D

def normalized_orbit(p, D):
    pts = list(bits(D))
    diffs = Counter((x-y) % p for x in pts for y in pts if x != y)
    images, stabilizer = set(), 0
    for s, count in diffs.items():
        if count < 3:
            continue
        a = pow(s, -1, p)
        V = {(a*x) % p for x in pts}
        for v in V:
            if (v-1) % p in V:
                continue
            image = mask((x-v) % p for x in V)
            images.add(image)
            stabilizer += image == D
    assert D in images and stabilizer and p*(p-1) % stabilizer == 0
    return images, p*(p-1)//stabilizer

U64 = (1 << 64)-1
swaps = [(1 << j, U64//((1 << (1 << j))+1)) for j in range(6)]
def translated_span(span, v):
    for j in bits(v):
        step, low = swaps[j]
        span = ((span & low) << step) | ((span >> step) & low)
    return span

def local_certificate(p, D):
    pts = list(bits(D))
    K = sorted({(x-y) % p for x in pts for y in pts})
    kset = set(K)
    traces = sorted({tuple(sorted((x+t) % p for x in pts if (x+t) % p in kset))
                     for t in range(p)})
    traces = [T for T in traces if T]
    incident = {x: [] for x in K}
    for i,T in enumerate(traces):
        for x in T:
            incident[x].append(i)
    rng = Random((D << 8) | p)
    order = K.copy()
    for trial in range(128):
        if trial:
            rng.shuffle(order)
        span = [1]*len(traces)
        cols = {}
        for x in order:
            bad = 1
            for i in incident[x]:
                bad |= span[i]
            free = U64 ^ bad
            if not free:
                break
            if trial:
                offset = rng.randrange(64)
                upper = (free >> offset) << offset
                if upper:
                    free = upper
            v = (free & -free).bit_length()-1
            cols[x] = v
            for i in incident[x]:
                span[i] |= translated_span(span[i], v)
        else:
            # Independent verification on every literal translate. On a
            # compatible pair of distinct holes their symmetric difference
            # is a nonempty subset of such a trace, so their XORs differ.
            checks = 0
            for t in range(p):
                sums = {0}
                for d in pts:
                    x = (d+t) % p
                    if x in cols:
                        new = {z ^ cols[x] for z in sums}
                        assert sums.isdisjoint(new)
                        sums.update(new)
                checks += len(sums)-1
            return trial+1, tuple((x,cols[x]) for x in K), checks
    return 0, (), 0

primes = [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]
total = Counter()
for p in primes:
    seen, visited, unresolved = set(), set(), []
    stat = Counter()
    hardest = None
    for D in normalized_shapes(p):
        assert D not in visited
        visited.add(D)
        if D in seen:
            continue
        orbit, labelled = normalized_orbit(p, D)
        assert not (orbit & seen)
        seen.update(orbit)
        stat["affine classes with repeated displacement"] += 1
        stat["labelled D with repeated displacement"] += labelled
        trial, cols, checks = local_certificate(p, D)
        if not trial:
            unresolved.append((list(bits(D)), labelled))
            continue
        stat["certified classes"] += 1
        stat["nonempty subset XOR checks"] += checks
        if hardest is None or trial > hardest[0]:
            hardest = (trial, list(bits(D)), cols, checks)
    assert seen == visited
    stat["normalized shapes"] = len(visited)
    stat["labelled D covered by low-multiplicity bound"] = (
        comb(p, 6)-stat["labelled D with repeated displacement"])
    assert stat["labelled D covered by low-multiplicity bound"] >= 0
    total.update(stat)
    print("p", p, dict(stat), "max attempts", hardest[0] if hardest else None,
          "unresolved", unresolved[:15], "unresolved count", len(unresolved),
          flush=True)
    if p == 79:
        print("rebuildable p=79 certificate (attempt,D,(residue,column),checks)",
              hardest, flush=True)
print("totals", dict(total), flush=True)
```
