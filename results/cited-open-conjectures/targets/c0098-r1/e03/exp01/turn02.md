```python
from itertools import combinations
from collections import Counter

p = 17
I = [0] + [pow(i, -1, p) for i in range(1, p)]
A = (0, 1, 2, 5, 14)
axis = tuple((x, 0, 0) for x in A)
e2, e3 = (0, 1, 0), (0, 0, 1)

def direction(P, Q):
    v = tuple((a-b) % p for a, b in zip(P, Q))
    assert any(v)
    u = I[next(c for c in reversed(v) if c)]
    return tuple(c*u % p for c in v)

def mask(v):
    x, y, z = v
    return 1 << (18 + 17*y + x if z else x if y else 17)

def to_points(Q, points):
    d = 0
    for P in points:
        d |= mask(direction(P, Q))
    return d

def directions(points):
    d = 0
    for i, Q in enumerate(points):
        d |= to_points(Q, points[:i])
    return d

# Check that the h <= 8 cutoff never omits a possible richest plane.
coarse = [(k, s, h) for k in (3, 4, 5) for s in range(1, 17-k)
          for h in range(k, 18)
          if k+s+h <= 16 and h+k*((17-k+s-1)//s-1) <= 16]
print("coarse maximum richest-plane h by k:",
      {k: max(h for j, s, h in coarse if j == k) for k in (3, 4, 5)})
assert all(h <= 8 for k, s, h in coarse)

# The one surviving (A,m,h) has h=k, so the seed already fixes all planar directions.
seed = axis + (e2,)
allowed = directions(seed)
assert allowed.bit_count() == 6
pool = [(x,y,0) for y in range(1,p) for x in range(p)
        if (x,y,0) != e2 and not to_points((x,y,0), seed) & ~allowed]
cores = [seed + tail for tail in combinations(pool, 3)
         if not directions(tail) & ~allowed
         and all(max(Counter(direction(P,Q) for Q in seed+tail if Q != P).values()) < len(A)
                 for P in seed+tail)]
print("normalized core count:", len(cores))
assert len(cores) == 1

for T in cores:
    base = T + (e3,)
    used = directions(base)
    hist = Counter()
    candidates = []
    for z in range(1,p):
        for y in range(p):
            for x in range(p):
                Q = (x,y,z)
                if Q == e3:
                    continue
                d = used | to_points(Q, base)
                hist[d.bit_count()] += 1
                if d.bit_count() <= 17:
                    candidates.append((Q,d))
    assert sum(hist.values()) == 16*17**2-1
    print("core:", T, "directions with e3:", used.bit_count())
    print("second-outside-point direction histogram:", sorted(hist.items()))
    print("eligible second outside points:", [Q for Q,d in candidates])

    live = Counter()
    witnesses = []
    def visit(points, d, cand):
        live[len(points)] += 1
        if len(points) == 17:
            pairs = Counter(direction(P,Q) for P,Q in combinations(points,2))
            assert sum(pairs.values()) == 136 and len(pairs) == d.bit_count() <= 17
            witnesses.append((points, sorted(pairs.items())))
            return
        for i, (Q,dq) in enumerate(cand):
            if len(points) + len(cand) - i < 17:
                break
            nxt = []
            for R, dr in cand[i+1:]:
                du = dq | dr | mask(direction(Q,R))
                if du.bit_count() <= 17:
                    nxt.append((R,du))
            visit(points+(Q,), dq, nxt)
    visit(base, used, candidates)
    print("visited nodes by size:", sorted(live.items()), "17-point survivors:", len(witnesses))
    for points, pairs in witnesses:
        print("witness:", points, "affine basis:", (axis[0], axis[1], e2, e3),
              "direction histogram:", pairs)
```
