```python
from collections import Counter
from itertools import combinations_with_replacement
from math import gcd

def neighborhoods(p, steps):
    full = (1 << p) - 1
    T = 1 | sum((1 << d) | (1 << (p-d)) for d in steps)
    return [((T << a) & full) | (T >> (p-a)) for a in range(p)]

def escape_min(N):
    T = N[0]
    # An optimum can use distinct shifts: replacing a repeated shift by
    # an unused shift cannot decrease the union.
    R = sorted((T & ~x for x in N[1:]), key=int.bit_count)
    t = T.bit_count()
    size = [t - r.bit_count() for r in R]
    lower = max(0, t - sum(size[:3]))
    best = t
    n = len(R)
    for i in range(n-2):
        if t - sum(size[i:i+3]) >= best:
            break
        for j in range(i+1, n-1):
            if t - size[i] - size[j] - size[j+1] >= best:
                break
            rem = R[i] & R[j]
            nr = rem.bit_count()
            for k in range(j+1, n):
                if nr - size[k] >= best:
                    break
                val = (rem & R[k]).bit_count()
                if val < best:
                    best = val
                    if best == lower:
                        return best
    return best

def rooted_six(N):
    A = [x ^ (1 << i) for i, x in enumerate(N)]
    def extend(v, forbidden, length):
        choices = A[v] & ~forbidden
        if length == 5:
            return choices.bit_count()
        forbidden |= N[v]
        total = 0
        while choices:
            bit = choices & -choices
            choices ^= bit
            total += extend(bit.bit_length()-1, forbidden, length+1)
        return total
    # Negation pairs paths with opposite first steps.
    return 2 * sum(extend(d, N[0], 2) for d in range(1, (len(N)+1)//2)
                   if A[0] & (1 << d))

def first_path(N, path=(0,)):
    if len(path) == 6:
        return path
    for v in range(len(N)):
        if v not in path and N[path[-1]] >> v & 1 and all(
                not (N[u] >> v & 1) for u in path[:-1]):
            answer = first_path(N, path+(v,))
            if answer is not None:
                return answer

def triple_hist(N):
    hist = Counter()
    best, witness = len(N)+1, None
    for a,b,c in combinations_with_replacement(range(1, len(N)), 3):
        val = (N[0] & ~(N[a] | N[b] | N[c])).bit_count()
        hist[val] += 1
        if val < best:
            best, witness = val, (a,b,c)
    return dict(sorted(hist.items())), witness

control = neighborhoods(41, (1,4,10))
assert escape_min(control) == min(triple_hist(control)[0]) == 1
assert all(bool(control[u] >> v & 1) == (j == i+1)
           for i,u in enumerate(range(0,21,4))
           for j,v in enumerate(range(0,21,4)) if i < j)
print("control m=1, rooted P6 count:", rooted_six(control), flush=True)

for p in (31,37,41):
    q = (p-1)//2
    for g in range(2,p):
        powers = [pow(g,i,p) for i in range(q)]
        reps = [min(x,p-x) for x in powers]
        if len(set(reps)) == q:
            break
    assert set(reps) == set(range(1,q+1))
    # In this ordering multiplication by g rotates the q step-pair bits.
    full = (1 << q) - 1
    seen = bytearray(1 << q)
    mhist, weighted, degrees = Counter(), Counter(), Counter()
    hits, nearest, max_paths, ap_yes = 0, None, 0, 0
    for mask in range(1, full+1):
        if seen[mask]:
            continue
        x, orbit = mask, 0
        while not seen[x]:
            seen[x] = 1
            orbit += 1
            x = ((x << 1) & full) | (x >> (q-1))
        assert x == mask
        steps = tuple(sorted(d for i,d in enumerate(reps) if mask >> i & 1))
        N = neighborhoods(p, steps)
        m = escape_min(N)
        mhist[m] += 1
        weighted[m] += orbit
        if m == 0:
            continue
        degrees[2*len(steps)] += 1
        n6 = rooted_six(N)
        max_paths = max(max_paths, n6)
        ap_yes += any(all(not (N[0] >> ((j*d) % p) & 1) for j in (2,3,4,5))
                      for d in steps)
        row = (n6, steps, m)
        if nearest is None or row < nearest:
            nearest = row
        if n6 == 0:
            hits += 1
            h, w = triple_hist(N)
            assert min(h) == m and first_path(N) is None
            print("COUNTEREXAMPLE p, positive steps, uncovered histogram, minimizing triple:",
                  p, steps, h, w, flush=True)
    burnside = sum(1 << gcd(q,i) for i in range(q)) // q - 1
    assert sum(mhist.values()) == burnside and sum(weighted.values()) == full
    print("p", p, "unit classes", burnside, "classes by m", dict(sorted(mhist.items())),
          "labeled step masks by m", dict(sorted(weighted.items())), flush=True)
    print("positive-m classes by degree", dict(sorted(degrees.items())),
          "with arithmetic-progression P6", ap_yes, "P6-free hits", hits, flush=True)
    if nearest is not None:
        n6, steps, m = nearest
        N = neighborhoods(p, steps)
        h, w = triple_hist(N)
        path = first_path(N)
        assert min(h) == m and (path is None) == (n6 == 0)
        print("rooted P6 count range among positive-m classes", (n6,max_paths),
              "minimum attained at positive steps", steps, "m", m,
              "minimizing triple", w, "uncovered histogram", h, "path", path, flush=True)
```
