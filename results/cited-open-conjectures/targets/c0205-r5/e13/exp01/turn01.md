```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def mate(m):
    return ((m & 21) << 1) | ((m & 42) >> 1)

I = range(3)
perms = list(permutations(I))
trees = []
for H in combinations(product(I, I), 5):  # (Y index, X index)
    seen = {0}
    for _ in range(5):
        for y, x in H:
            if x in seen or y + 3 in seen:
                seen.update((x, y + 3))
    if len(seen) == 6:
        trees.append(H)

forwards = [
    tuple((x, y, s) for x, y, s in zip(xs, ys, signs))
    for xs in combinations(I, 2)
    for ys in permutations(I, 2)
    for signs in product(range(2), repeat=2)
]
assert (len(trees), len(forwards)) == (81, 72)

@lru_cache(None)
def side(outdeg, indeg):
    choices = [[m for m in range(64)
                if m.bit_count() == d and not (m & (1 << (2*i)))]
               for i, d in enumerate(outdeg)]
    opts = []
    for a in product(*choices):
        if all(sum(((m >> (2*j)) & 3).bit_count() for m in a) == indeg[j]
               for j in I):
            opts.append(tuple(v for m in a for v in (m, mate(m))))

    # For each local shore pair, bit t says internal completion t has no P->Q arc.
    cuts = [[], [], []]
    full = (1 << len(opts)) - 1
    for q in range(64):
        ok = [sum(1 << t for t, r in enumerate(opts) if not (r[v] & q))
              for v in range(6)]
        allow = [full] * 64
        for p in range(64):
            if p & q:
                continue
            if p:
                b = p & -p
                allow[p] = allow[p ^ b] & ok[b.bit_length()-1]
            s = 6 - (p | q).bit_count()
            if s <= 2 and allow[p]:
                cuts[s].append((p, q, allow[p]))
    return opts, cuts

def incidence(endpoints):
    return [sum(1 << e for e, v in enumerate(endpoints) if (1 << v) & m)
            for m in range(64)]

def graphrows(X, Y, heavy, forward):
    r = list(X) + [m << 6 for m in Y]
    for y, x in heavy:
        r[y+6] |= 1 << x
    for x, y in forward:
        r[x] |= 1 << (y+6)
    return tuple(r)

seen = set()
nhist, shist = Counter(), Counter()
best, example = -1, None
reps = weighted_total = 0

for H, F in product(trees, forwards):
    if (H, F) in seen:
        continue
    orbit = {
        (tuple(sorted((py[y], px[x]) for y, x in H)),
         tuple(sorted((px[x], py[y], s) for x, y, s in F)))
        for px, py in product(perms, repeat=2)
    }
    assert not (orbit & seen)
    seen.update(orbit)
    w = len(orbit)
    reps += 1

    X, xc = side(tuple(3 - sum(x == i for x, y, s in F) for i in I),
                 tuple(4 - sum(x == i for y, x in H) for i in I))
    Y, yc = side(tuple(4 - sum(y == i for y, x in H) for i in I),
                 tuple(3 - sum(y == i for x, y, s in F) for i in I))
    nx, ny = len(X), len(Y)
    weighted_total += w * nx * ny
    if not (nx and ny):
        continue

    heavy = [(2*y+b, 2*x+b) for y, x in H for b in range(2)]
    forward = [(2*x+b, 2*y+(b^s)) for x, y, s in F for b in range(2)]
    ht, hh = map(incidence, zip(*heavy))
    ft, fh = map(incidence, zip(*forward))
    full = (1 << (nx*ny)) - 1
    bad, private = 0, [0]*5
    spread = {}

    # Bit i*ny+j represents the joint choice (X[i],Y[j]).
    # Any obstruction with |S|<2 can be padded to size 2 while
    # retaining one vertex on each shore (the endpoints for a private cut).
    for sx in range(3):
        for px, qx, xm in xc[sx]:
            for py, qy, ym in yc[2-sx]:
                if not (px | py) or not (qx | qy) or (ft[px] & fh[qy]):
                    continue
                cross = ht[py] & hh[qx]
                if cross and (cross & (cross-1) or cross & 0b1010101010):
                    continue
                if xm not in spread:
                    spread[xm] = sum(1 << (i*ny) for i in bits(xm))
                rect = spread[xm] * ym
                if cross:
                    private[(cross.bit_length()-1)//2] |= rect
                else:
                    bad |= rect

    states = [full]
    for mask in private:
        states = [z & ~mask for z in states] + [z & mask for z in states]
    assert sum(z.bit_count() for z in states) == nx*ny
    for flags, z in enumerate(states):
        k = flags.bit_count()
        nhist[k] += w*z.bit_count()
        good = z & ~bad
        shist[k] += w*good.bit_count()
        if good and k > best:
            j = (good & -good).bit_length()-1
            best = k
            example = graphrows(X[j//ny], Y[j%ny], heavy, forward)

assert len(seen) == 81*72 and sum(nhist.values()) == weighted_total
print("tree/matching patterns, relabeling representatives:", len(seen), reps)
print("degree-compatible completions (fixed sheet and orbit labels):", weighted_total)
print("joint private heavy orbits, bins 0..5, before connectivity:",
      [nhist[i] for i in range(6)])
print("same bins, strongly 3-connected only:", [shist[i] for i in range(6)])
print("strong total:", sum(shist.values()), "minimal strong total:", shist[5])

if example is not None:
    D = example
    V = (1 << 12)-1
    T = tuple(sum(1 << u for u in range(12) if D[u] & (1 << v))
              for v in range(12))
    deletions = [sum(1 << v for v in s) for k in range(3)
                 for s in combinations(range(12), k)]

    def reach(rows, u, live):
        seenmask = front = 1 << u
        while front:
            nxt = 0
            for v in bits(front):
                nxt |= rows[v]
            front = nxt & live & ~seenmask
            seenmask |= front
        return seenmask

    passed = 0
    for s in deletions:
        live = V ^ s
        u = next(bits(live))
        passed += reach(D, u, live) == reach(T, u, live) == live
    assert passed == len(deletions) == 79
    deg = [(T[v].bit_count(), D[v].bit_count()) for v in range(12)]
    assert deg == [(4,3)]*6 + [(3,4)]*6
    witnesses = {}
    for u in range(12):
        for v in bits(D[u]):
            assert u != v and D[u^1] & (1 << (v^1))
            R = list(D)
            R[u] ^= 1 << v
            witnesses[u,v] = next(
                (tuple(bits(s)) for s in deletions
                 if not (s & ((1 << u) | (1 << v)))
                 and not (reach(R, u, V ^ s) & (1 << v))), None)
    critical = sum(s is not None for s in witnesses.values())
    assert len(witnesses) == 42 and critical == 32 + 2*best
    print("best strong example; row masks, bit j = arc to j:", D)
    print("deletion sets passed:", passed, "critical arcs:", critical, "/ 42")
    print("orbit representatives (tail,head,separator); None = dispensable:")
    print([(u,v,s) for (u,v),s in witnesses.items() if not (u & 1)])
```
