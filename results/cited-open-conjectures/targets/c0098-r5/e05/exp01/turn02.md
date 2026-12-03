```python
from itertools import combinations
from collections import Counter

p = 19
inv = [0] + [pow(x, -1, p) for x in range(1, p)]

def slope(a, b):
    dx, dy = a[0]-b[0], a[1]-b[1]
    return dx*inv[dy % p] % p if dy % p else p

def line_rep(B):
    return min(tuple(sorted((x-a)*inv[(b-a) % p] % p for x in B))
               for a in B for b in B if a != b)

# The only surviving population/cost pattern is (3,4),(6,7),(6,7).
# Reconstruct its slices with a marked off-axis point normalized to (0,1).
def slices(B, s, d):
    seed = tuple((x, 0) for x in B) + ((0, 1),)
    fixed = {slope((0, 1), (b, 0)) for b in B}
    req = {}
    for y in range(1, p):
        for x in range(p):
            a = (x, y)
            if a in seed:
                continue
            hits = Counter(slope(a, b) for b in seed)
            if max(hits.values()) < len(B):
                req[a] = set(hits) - {p}

    for extra in combinations(sorted(set(range(p))-fixed), d-len(fixed)):
        mask = fixed.union(extra)
        pool = [a for a, r in req.items() if r <= mask]
        def extend(A, pool, left):
            if not left:
                actual = {slope(a, b) for a, b in combinations(A, 2)}
                if actual == mask | {p}:
                    yield A
                return
            for i in range(len(pool)-left+1):
                a = pool[i]
                if max(Counter(slope(a, b) for b in A).values()) >= len(B):
                    continue
                nxt = [b for b in pool[i+1:] if slope(a, b) in mask or a[1] == b[1]]
                yield from extend(A+(a,), nxt, left-1)
        yield from extend(seed, pool, s-1)

# Indices 0..18 encode (h,1,0), 19 encodes (1,0,0);
# 20+19*y+x encodes (x,y,1).
def direction(a, b):
    dx, dy, dz = ((a[i]-b[i]) % p for i in range(3))
    if dz:
        return 20 + 19*(dy*inv[dz] % p) + dx*inv[dz] % p
    if dy:
        return dx*inv[dy] % p
    assert dx
    return 19

def mask_to(v, A):
    result = 0
    for a in A:
        result |= 1 << direction(v, a)
    return result

def exterior(A2):
    A = tuple((x, y, 0) for x, y in A2)
    O = (0, 0, 1)
    base = mask_to(O, A)
    for a, b in combinations(A, 2):
        base |= 1 << direction(a, b)
    assert base.bit_count() == 18

    cross_only = 0
    pool = []
    for z in range(1, p):
        for y in range(p):
            for x in range(p):
                v = (x, y, z)
                if v == O:
                    continue
                need = base | mask_to(v, A)
                if need.bit_count() <= p:
                    cross_only += 1
                    need |= 1 << direction(v, O)
                    if need.bit_count() <= p:
                        pool.append((v, need))

    counts = Counter()
    def visit(selected, start, used):
        size = len(A)+1+len(selected)
        counts[size] += 1
        if size == p:
            S = A+(O,)+selected
            D = sorted({direction(a, b) for a, b in combinations(S, 2)})
            assert len(set(S)) == p and len(D) == used.bit_count() <= p
            assert all(v in S for v in [(0,0,0),(1,0,0),(0,1,0),(0,0,1)])
            vectors = [(h,1,0) if h < p else (1,0,0) if h == p
                       else ((h-20) % p,(h-20)//p,1) for h in D]
            print("COUNTEREXAMPLE:", S, "frame det 1; directions", vectors)
            return
        for i in range(start, len(pool)):
            v, need = pool[i]
            union = used | need | mask_to(v, selected)
            if union.bit_count() <= p:
                visit(selected+(v,), i+1, union)
    visit((), 0, base)
    return cross_only, dict(sorted(counts.items()))

reps = sorted({line_rep((0,1)+rest) for rest in combinations(range(2,p), 2)})
totals = Counter()
hist = Counter()
for B in reps:
    small = list(slices(B, 3, 4))
    rich = list(slices(B, 6, 7))
    totals["small"] += len(small)
    totals["rich"] += len(rich)
    if small and rich:
        print("common line representative:", B, "small slices:", small)
        for A in rich:
            cross_only, nodes = exterior(A)
            print("rich slice:", A, "second exterior candidates before O-chord:",
                  cross_only, "retained nodes by total size:", nodes)
            hist.update(nodes)
print("slice totals over all 14 line representatives:", dict(totals))
print("exterior exhaustion (m,N)=(4,10):",
      {n: hist[n] for n in range(11,20)})
assert len(reps) == 14 and totals == {"small": 1, "rich": 3}

# Independent check of the quotient obstruction for a saturated
# three-plane budget: normalize two distinct rays to the coordinate axes.
quotient = Counter()
for x in range(1,p):
    for y in range(1,p):
        Q = ((0,0),(1,0),(0,1),(x,y))
        quotient[len({slope(a,b) for a,b in combinations(Q,2)})] += 1
print("quotient directions for all 324 normalized fourth points:",
      dict(sorted(quotient.items())))
```
