```python
from itertools import combinations, permutations, product
from collections import Counter
from math import factorial

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def mask(xs):
    return sum(1 << x for x in xs)

def transpose(rows):
    cols = [0] * len(rows)
    for u, row in enumerate(rows):
        for v in bits(row):
            cols[v] |= 1 << u
    return cols

def reach(rows, x, deleted):
    seen = todo = 1 << x
    while todo:
        b = todo & -todo
        todo ^= b
        add = rows[b.bit_length()-1] & ~(seen | deleted)
        seen |= add
        todo |= add
    return seen

def heavy(rows):
    cols = transpose(rows)
    return [(u, v) for u, row in enumerate(rows) if row.bit_count() > 3
            for v in bits(row) if cols[v].bit_count() > 3]

small = [0] * 8
for z in (0, 4):
    for i, j in permutations(range(4), 2):
        if (i, j) not in ((0, 1), (1, 2), (2, 0)):
            small[z+i] |= 1 << (z+j)
for i in range(3):
    small[i] |= 1 << (4+i)
for i, ns in enumerate(((0, 1), (1, 2), (2, 3), (0,))):
    small[4+i] |= mask(ns)
path = [140,352,25,529,98,70,42,14337,1539,5380,2572,12432,10384,1376]
mixed = [262,517,97,112,4192,8272,52,15,3586,3456,2944,12298,8344,5129]
for u, v, w, z in ((2,5,11,1), (3,6,13,0)):
    assert mixed[u] >> v & 1 and mixed[w] >> z & 1
    assert not (mixed[u] >> z & 1 or mixed[w] >> v & 1)
    mixed[u] ^= (1 << v) | (1 << z)
    mixed[w] ^= (1 << v) | (1 << z)

def port_data(rows, sizes):
    n = len(rows)
    deg = [c.bit_count() for c in transpose(rows)]
    assert set(zip(map(int.bit_count, rows), deg)) == {(3,4), (4,3)}
    separators = []
    for x, y in heavy(rows):
        cutrows = rows.copy()
        cutrows[x] ^= 1 << y
        others = [i for i in range(n) if i not in (x, y)]
        cuts = []
        for r in range(max(sizes)+3):
            for t in combinations(others, r):
                d = mask(t)
                if any(c & d == c for c in cuts):
                    continue
                if not (reach(cutrows, x, d) >> y & 1):
                    cuts.append(d)
        separators.append((y, cuts))
    result = {}
    for r in sizes:
        ports = []
        for p in combinations(range(n), r):
            pm = mask(p)
            # P costs nothing internally: no retained arc enters P.
            # A bypass from a port tail can still start there.
            forced = sum(y not in p and
                         all((c & ~pm).bit_count() > 2 for c in cuts)
                         for y, cuts in separators)
            ports.append((p, sum(deg[i] == 4 for i in p), forced))
        result[r] = ports
    return result

sdat = port_data(small, (3,))
pdat = port_data(path, (3,4))
mdat = port_data(mixed, (3,4))

def screen(a, b, r, independent):
    left = Counter((j, f) for _, j, f in a[r])
    right = Counter((j, f) for _, j, f in b[r])
    hist = Counter()
    for (j, f), w in left.items():
        for (k, g), t in right.items():
            if j == k:
                hist[f+g] += w*t*(factorial(j)*factorial(r-j))**(1+independent)
    print("screen", "independent" if independent else "paired", r,
          "total", sum(hist.values()), "survive", hist[0],
          "forced-removable histogram", sorted(hist.items()), flush=True)
    return hist

sh = screen(sdat, pdat, 3, False)
assert sum(sh.values()) == 15792
for r in (3,4):
    screen(pdat, mdat, r, True)

# One bit for each deletion S. Field zero starts at the least surviving
# vertex. Field i>0 starts at the tail of heavy arc i and forbids that arc.
base = small + [m << 8 for m in path]
n = len(base)
H = heavy(base)
assert len(H) == 17
S = [mask(t) for r in range(3) for t in combinations(range(n), r)]
L = len(S)
assert L == 254
live = [sum(1 << j for j, s in enumerate(S) if not (s >> i & 1))
        for i in range(n)]
root = []
used = 0
for a in live:
    root.append(a & ~used)
    used |= a
F = (1 << L) - 1
repeat = sum(1 << (i*L) for i in range(len(H)+1))
all_live = [a*repeat for a in live]
init = root.copy()
passes = {}
for i, (x, y) in enumerate(H, 1):
    init[x] |= live[x] << (i*L)
    passes[x,y] = ~(F << (i*L))
pred = [[] for _ in base]
out = [tuple(bits(m)) for m in base]
for x, ys in enumerate(out):
    for y in ys:
        pred[y].append((x, passes.get((x,y), -1)))

def propagate(preds, start, active):
    reached = start.copy()
    while True:
        changed = False
        for v, incoming in enumerate(preds):
            z = old = reached[v]
            if z == active[v]:
                continue
            for u, edgepass in incoming:
                z |= reached[u] & edgepass
            z &= active[v]
            if z != old:
                reached[v] = z
                changed = True
        if not changed:
            return reached

indeg = [v.bit_count() for v in transpose(base)]
hist = Counter()
screen_strong = Counter()
best = -1
total = 0
for p, j, f in sdat[3]:
    for q, k, g in pdat[3]:
        if j != k:
            continue
        for t in permutations(q):
            if any(indeg[a] != indeg[8+b] for a,b in zip(p,t)):
                continue
            total += 1
            head = list(range(n))
            for a,b in zip(p,t):
                head[a], head[8+b] = 8+b, a
            backwards = [[(head[y], -1) for y in ys] for ys in out]
            if propagate(backwards, root, live) != live:
                continue
            reached = propagate([pred[head[v]] for v in range(n)], init, all_live)
            if any((z & F) != a for z,a in zip(reached, live)):
                continue
            bad = []
            for i,(x,y) in enumerate(H, 1):
                v = head[y]
                fail = live[x] & live[v] & ~(reached[v] >> (i*L))
                if fail:
                    bad.append((x, v, S[(fail & -fail).bit_length()-1]))
            score = len(bad)
            assert score <= len(H)-f-g
            hist[score] += 1
            screen_strong[f+g] += 1
            if score > best:
                best = score
                winner = (p, t, [mask(head[y] for y in ys) for ys in out], bad)

assert total == 15792
print("small strong", sum(hist.values()), "not strong", total-sum(hist.values()),
      "strong screen survivors", screen_strong[0],
      "critical heavy histogram", sorted(hist.items()), flush=True)
p,t,rows,bad = winner
rev = transpose(rows)
full = (1 << n)-1
for d in S:
    allowed = full ^ d
    x = (allowed & -allowed).bit_length()-1
    assert reach(rows,x,d) == reach(rev,x,d) == allowed
direct = []
for x,y in heavy(rows):
    tmp = rows.copy()
    tmp[x] ^= 1 << y
    for d in S:
        if d & ((1 << x) | (1 << y)):
            continue
        u = reach(tmp,x,d)
        if not (u >> y & 1):
            direct.append((x,y,u,d))
            break
assert {(x,y,d) for x,y,u,d in direct} == set(bad)
print("small best", best, "ports (local labels, zipped)", p,t,
      "rows", rows, "checks", L, "critical (tail,head,U,S)", direct)
```
