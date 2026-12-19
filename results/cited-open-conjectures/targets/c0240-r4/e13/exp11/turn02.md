```python
from math import gcd
from random import Random

def punctured_lines(q):
    v = q*q + q + 1
    units = [u for u in range(1, v) if gcd(u, v) == 1]
    reps = set()
    normalized = 0

    # Every perfect difference set has a unique ordered pair at difference 1.
    def extend(line, used):
        nonlocal normalized
        if len(line) == q+1:
            assert used.bit_count() == v-1
            normalized += 1
            for p in line:
                reps.add(min(tuple(sorted((u*(x-p)) % v for x in line if x != p))
                             for u in units))
            return
        for x in range(line[-1]+1, v-(q-len(line))):
            mask = 0
            for y in line:
                mask |= (1 << (x-y)) | (1 << (v+y-x))
            if mask.bit_count() == 2*len(line) and not (used & mask):
                extend(line+(x,), used | mask)

    extend((0,1), (1 << 1) | (1 << (v-1)))
    return normalized, sorted(reps)

def rank(columns):
    pivots = {}
    for a in columns:
        while a:
            j = a.bit_length()
            if j not in pivots:
                pivots[j] = a
                break
            a ^= pivots[j]
    return len(pivots)

def find_certificate(n, B, seed):
    # A d-row binary matrix whose columns on every B+t form a basis.
    # Each coset of its row space can contribute at most one family member.
    rng = Random(seed)
    d = len(B)
    N = 1 << d
    edges = [tuple((t+x) % n for x in B) for t in range(n)]
    incident = [[e for e in range(n) if x in edges[e]] for x in range(n)]
    tries = 0
    best = d*n
    for attempt in range(15):
        cols = [rng.randrange(1, N) for x in range(n)]
        ranks = [rank(cols[y] for y in edge) for edge in edges]
        for step in range(450):
            bad = [i for i in range(n) if ranks[i] < d]
            if not bad:
                assert all(rank(cols[(x+t) % n] for x in B) == d for t in range(n))
                return cols, tries, 0
            tries += 1
            best = min(best, sum(d-r for r in ranks))
            x = rng.choice(edges[rng.choice(bad)])
            scores = [0]*N
            for i in incident[x]:
                span = {0}
                for y in edges[i]:
                    if y != x and cols[y] not in span:
                        span.update([a ^ cols[y] for a in span])
                for a in span:
                    scores[a] -= 1
            maximum = max(scores[1:])
            choices = [a for a in range(1, N) if scores[a] == maximum and a != cols[x]]
            if choices and rng.randrange(32):
                cols[x] = rng.choice(choices)
            else:
                cols[x] = rng.randrange(1, N)
            for i in incident[x]:
                ranks[i] = rank(cols[y] for y in edges[i])
    return None, tries, best

for q in (2,3,4,5,7):
    v = q*q+q+1
    normalized, reps = punctured_lines(q)
    print("q", q, "normalized lines", normalized, "punctured unit classes", len(reps), flush=True)
    for m in ((1,2) if q <= 3 else (1,)):
        # I = sum_{s!=r} #{holes witnessing both residues r and s}.
        # I/H = coeff/2^(mq); only the exceptions to I <= H need matrices.
        coeff = 2*q*(m+1) + q*(q-1)*(m+1)**2
        assert coeff > 1 << (m*q)
        n = v*m
        for j, C in enumerate(reps):
            B = tuple(x for x in range(1,n) if x % v == 0 or x % v in C)
            cols, steps, deficit = find_certificate(n, B, 913723*q+519*m+j)
            print("q,m", (q,m), "L\\{0}", C, "optimum" if cols else "UNRESOLVED",
                  (1 << (n-len(B))) if cols else ("least deficit", deficit),
                  "steps", steps, "columns", cols, flush=True)
```
