```python
from collections import Counter
from math import gcd

def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b

def points(x):
    return [b.bit_length() - 1 for b in bits(x)]

def mask(xs):
    return sum(1 << x for x in xs)

def rot(x, t, n):
    return ((x << t) & ((1 << n) - 1)) | (x >> (n - t))

def submasks(x):
    s = x
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & x

def neighbors(D, translates, cap):
    # Q is incompatible iff it hits D\T for every eligible translate T.
    misses = sorted({D & ~T for T in translates}, key=int.bit_count)
    out = []
    def visit(Q, removable):
        if any(not (Q & m) for m in misses):
            return
        out.append(Q)
        while removable and len(out) < cap:
            b = removable & -removable
            removable ^= b
            visit(Q ^ b, removable)
    visit(D, D)
    return out

def optimize(n, D, E):
    E = sorted(set(E))
    m = len(E)
    if not m:
        return "empty", 0
    Ts = sorted({rot(D, t, n) for t in range(n)})
    others = [T for T in Ts if T != D]
    # Every private Q (contained only in D) is a neighbor of every e.
    private_lb = (1 << D.bit_count()) - sum(1 << (D & T).bit_count() for T in others)
    if private_lb >= m:
        return "common-count", 0
    if len(neighbors(D, others, m)) == m:
        return "common-enumerated", 0

    adj = {}
    for e in E:
        a = neighbors(D, (T for T in others if not (e & ~T)), m)
        if len(a) < m:
            adj[e] = a
    mate = {}
    def augment(e, seen):
        for Q in adj[e]:
            if Q not in seen:
                seen.add(Q)
                if Q not in mate or augment(mate[Q], seen):
                    mate[Q] = e
                    return True
        return False
    for e in adj:
        augment(e, set())
    gain = len(adj) - len(mate)
    if gain:
        X = set(adj) - set(mate.values())
        todo = list(X)
        while todo:
            for Q in adj[todo.pop()]:
                assert Q in mate
                if mate[Q] not in X:
                    X.add(mate[Q])
                    todo.append(mate[Q])
        N = set().union(*(set(adj[e]) for e in X))
        assert len(X) - len(N) == gain
        assert all(any(not ((e | f) & ~T) for T in Ts) for e in X for f in X)
        # Recompute the claimed full neighborhood directly, without DFS or matching.
        assert N == {Q for Q in submasks(D)
                     if any(not any(not ((Q | e) & ~T) for T in Ts) for e in X)}
        print("COUNTEREXAMPLE", "n", n, "B", points(((1 << n)-1) ^ D),
              "D", points(D), "X", [points(e) for e in sorted(X)],
              "N", [points(Q) for Q in sorted(N)], "gain", gain,
              "family_size", (1 << D.bit_count()) + gain, flush=True)
    return "individual-matching", gain

D = mask([0, 1, 3])
Ts = [rot(D, t, 7) for t in range(7)]
print("Fano singleton neighborhoods:",
      {x: [points(Q) for Q in submasks(D)
           if not any(not ((Q | (1 << x)) & ~T) for T in Ts)]
       for x in points(127 ^ D)}, flush=True)

# Exhaust all singleton constructions up to affine equivalence; D=G is trivial.
for n in range(2, 21):
    full = (1 << n) - 1
    units = [u for u in range(1, n) if gcd(u, n) == 1]
    seen = bytearray(1 << n)
    stats = Counter()
    for D in range(1, full):
        if seen[D]:
            continue
        coords = points(D)
        for u in units:
            A = mask((u*x) % n for x in coords)
            for t in range(n):
                seen[rot(A, t, n)] = 1
        if all(D & rot(D, t, n) for t in range(n)):
            method, gain = optimize(n, D, bits(full ^ D))
            stats[method] += 1
            if gain:
                raise SystemExit
    print("singleton", n, "eligible affine classes", sum(stats.values()), dict(stats), flush=True)

# Every unit step and every allowed length for these Singer bases.
for n, base in [(7,[0,1,3]), (13,[0,1,3,9]), (21,[0,1,4,14,16]),
                (31,[0,1,3,8,12,18])]:
    assert sorted((a-b) % n for a in base for b in base if a != b) == list(range(1,n))
    for r in range(1, n.bit_length()):
        stats = Counter()
        sizes = []
        for u in range(1, n):
            if gcd(u,n) != 1:
                continue
            R = mask((i*u) % n for i in range(r))
            D = 0
            for a in base:
                D |= rot(R, a, n)
            E = {e for t in range(n) for e in submasks(rot(R,t,n)) if e & ~D}
            method, gain = optimize(n, D, E)
            stats[method] += 1
            sizes.append(len(E))
            if gain:
                print("Singer parameters", n, base, r, u)
                raise SystemExit
        print("Singer", n, "r", r, "|E| range", (min(sizes),max(sizes)),
              "zero-gain steps", dict(stats), flush=True)
```
