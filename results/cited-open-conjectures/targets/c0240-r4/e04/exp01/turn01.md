```python
from collections import Counter
from math import isqrt
from random import Random

def affine_key(D, p):
    # Every affine orbit has a representative containing 0 and 1.
    return min(tuple(sorted((x-y)*pow(z-y, -1, p) % p for x in D))
               for y in D for z in D if y != z)

def best_arc(D, p):
    best = (p, 0, 0)
    for m in range(1, p):
        E = [(m*x) % p for x in D]
        for s in E:
            best = min(best, (max((x-s) % p for x in E), m, s))
    return best

def column_certificate(D, p, m, s):
    Q = sorted((m*x-s) % p for x in D)
    H = {(x-y) % p for x in Q for y in Q}
    order = sorted(H, key=lambda x: (x+p//2) % p - p//2)
    for trial in range(256):
        rng = Random(p*1000000 + sum(1 << x for x in Q) + trial)
        coords, choices = order[:], list(range(1, 32))
        if trial:
            rng.shuffle(coords)
        spans = [{0} for _ in range(p)]
        C = {}
        for x in coords:
            shifts = [(x-q) % p for q in Q]
            forbidden = set().union(*(spans[t] for t in shifts))
            if trial:
                rng.shuffle(choices)
            c = next((v for v in choices if v not in forbidden), None)
            if c is None:
                break
            C[x] = c
            for t in shifts:
                spans[t] |= {y ^ c for y in spans[t]}
        else:
            return tuple(C.get(m*x % p, 0) for x in range(p)), trial
    return None, None

def verify(D, p, C):
    # Check every subset XOR afresh, on the original (undilated) blocks.
    H = {(x-y) % p for x in D for y in D}
    assert all(1 <= C[x] <= 31 for x in H)
    sizes = Counter()
    for t in range(p):
        T = sorted({(x+t) % p for x in D} & H)
        sums = [0]
        for x in T:
            sums += [z ^ C[x] for z in sums]
        assert len(set(sums)) == 1 << len(T)
        sizes[len(T)] += 1
    return dict(sorted(sizes.items()))

def anchor_bound(D, p):
    # In a strict winner all holes have at least three witnesses.
    # For each possible pair anchor {0,h}, count every hole that
    # passes this necessary condition and shares a witness with it.
    W = {}
    for t in range(p):
        holes = [0]
        for x in D:
            bit = 1 << ((x+t) % p)
            holes += [X | bit for X in holes]
        for X in holes:
            W[X] = W.get(X, 0) | (1 << t)
    eligible = [v for v in W.values() if v.bit_count() >= 3]
    counts = []
    for h in range(1, p//2+1):  # swapping endpoints accounts for -h
        v = W.get(1 | (1 << h), 0)
        if v.bit_count() >= 3:
            counts.append((sum(bool(v & w) for w in eligible), h))
    return max(counts, default=(0, 0))

total = Counter()
nonrect = Counter()
worst_anchor = (0,)
last_nonrect = None
failures = []
print("p  separated_parameters  affine_classes  affine_intervals  3w<p  XOR_verified")
for p in range(7, 91):
    if any(p % q == 0 for q in range(2, isqrt(p)+1)):
        continue
    reps = {}
    raw = 0
    for a in (3, 4):
        b = 5-a
        for u in range(a+1, p-b):  # positive gap on each side
            D = tuple(range(a)) + tuple(range(u, u+b))
            reps.setdefault(affine_key(D, p), (a, u, D))
            raw += 1
    interval = int(affine_key(tuple(range(5)), p) in reps)
    rect = verified = 0
    for a, u, D in reps.values():
        w, m, s = best_arc(D, p)
        small = 3*w < p
        rect += small
        count, h = anchor_bound(D, p)
        worst_anchor = max(worst_anchor, (count, p, a, u, h))
        C, trial = column_certificate(D, p, m, s)
        if C is None:
            failures.append((p, a, u, w, count))
            assert not small, ("rectified greedy failed", p, D)
        else:
            profile = verify(D, p, C)
            verified += 1
            total["restarts_needed"] += int(trial > 0)
            if small:
                assert trial == 0
            else:
                last_nonrect = (p, a, u, w, m, s, C, profile, count, h)
        if not small:
            nonrect[count] += 1
        total["anchor_bound_above_32"] += int(count > 32)
    print(p, raw, len(reps), interval, rect, verified)
    total.update(raw=raw, classes=len(reps), affine_intervals=interval,
                 rectified=rect, verified=verified)

print("TOTAL", dict(total))
print("nonrectified classes by largest three-witness pair-anchor bound:",
      sorted(nonrect.items()))
print("largest anchor bound (count,p,a,u,h):", worst_anchor)
print("last nonrectified certificate (p,a,u,w,m,s,columns in residue order,"
      " trace-size histogram,anchor bound,h):", last_nonrect)
print("uncertified by columns (p,a,u,w,anchor bound):", failures)
```
