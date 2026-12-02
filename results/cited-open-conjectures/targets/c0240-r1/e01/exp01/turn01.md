```python
from collections import Counter
from itertools import combinations_with_replacement
from time import monotonic

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def submasks(x):
    y = x
    while True:
        yield y
        if not y:
            return
        y = (y - 1) & x

def mask(xs):
    return sum(1 << x for x in xs)

def orbit_key(xs, n, signs=(1,)):
    return min(tuple(sorted((s * (x - a)) % n for x in xs))
               for a in xs for s in signs)

def solve(n, D, seconds):
    deadline = monotonic() + seconds
    k = len(D)
    target = (1 << k) + 1
    blocks = [mask((x + u) % n for x in D) for u in range(n)]
    hosts = {}
    for u, block in enumerate(blocks):
        if block not in blocks[:u]:
            for x in submasks(block):
                hosts[x] = hosts.get(x, 0) | (1 << u)

    # A vertex with only one distinct host forces the whole clique into
    # that host's power set. It cannot participate in a counterexample.
    eligible = {x: h for x, h in hosts.items() if h & (h - 1)}
    by_host = {u: [] for u in range(n)}
    for x, h in eligible.items():
        for u in bits(h):
            by_host[u].append(x)

    reps = {}
    for x in submasks(blocks[0]):
        if x and x in eligible:
            reps.setdefault(orbit_key(tuple(bits(x)), n), x)

    nodes = hard_anchors = largest_pool = 0
    for M in sorted(reps.values(), key=lambda x: -x.bit_count()):
        if monotonic() > deadline:
            raise TimeoutError
        m = M.bit_count()
        # A maximum-size omission can be translated into D. Every other
        # omission has size <= m and shares at least one host with M.
        pool = {x for u in bits(hosts[M]) for x in by_host[u]
                if x.bit_count() <= m}
        largest_pool = max(largest_pool, len(pool))
        if len(pool) < target:
            continue
        hard_anchors += 1
        V = sorted(pool, key=lambda x: (-hosts[x].bit_count(), x))
        host_vertices = [0] * n
        for i, x in enumerate(V):
            for u in bits(hosts[x]):
                host_vertices[u] |= 1 << i
        neighborhood = {}
        A = []
        for i, x in enumerate(V):
            h = hosts[x]
            if h not in neighborhood:
                p = 0
                for u in bits(h):
                    p |= host_vertices[u]
                neighborhood[h] = p
            A.append(neighborhood[h] ^ (1 << i))

        def find(P, need):
            nonlocal nodes
            nodes += 1
            if nodes % 64 == 0 and monotonic() > deadline:
                raise TimeoutError
            if need == 0:
                return ()
            if P.bit_count() < need:
                return None
            order, colors = [], []
            left, color = P, 0
            while left:
                color += 1
                q = left
                while q:
                    b = q & -q
                    i = b.bit_length() - 1
                    order.append(i)
                    colors.append(color)
                    left ^= b
                    q = (q ^ b) & ~A[i]
                if color + left.bit_count() < need:
                    return None
            for i, c in zip(reversed(order), reversed(colors)):
                if c < need:
                    return None
                ans = find(P & A[i], need - 1)
                if ans is not None:
                    return (V[i],) + ans
                P ^= 1 << i
            return None

        ans = find((1 << len(V)) - 1, target)
        if ans is not None:
            W = sorted(ans)
            assert len(set(W)) == target
            shifts = [next(u for u, C in enumerate(blocks) if (x | y) & ~C == 0)
                      for x, y in combinations_with_replacement(W, 2)]
            print("COUNTEREXAMPLE n,D,B =", n, D, sorted(set(range(n)) - set(D)))
            print("omission masks =", W)
            print("shifts in combinations_with_replacement order =", shifts, flush=True)
            raise SystemExit
    return len(hosts), len(eligible), len(reps), largest_pool, hard_anchors, nodes

def pattern(k, a):
    if k == 5:
        return (0, 1, 2, a, a + 1)
    if k == 6:
        return (0, 1, 2, a, 2*a, 3*a)
    return (0, 1, -1, a, -a, a-1, 1-a)

start = monotonic()
cache = {}
for n, k, a in [(13, 5, 5), (19, 6, 3), (19, 7, 8)]:
    D = tuple(sorted({x % n for x in pattern(k, a)}))
    try:
        stats = solve(n, D, 8)
        print("seed n,D,optimum,(all omissions,multihost,anchor orbits,largest pool,"
              "anchors needing clique search,search nodes) =", n, D, 1 << k, stats, flush=True)
        cache[n, orbit_key(D, n, (1, -1))] = stats
    except TimeoutError:
        print("seed timeout", n, D, flush=True)

counts = Counter()
timeouts = []
not_run = Counter()
for n in range(6, 33):
    for k in (5, 6, 7):
        if n <= k:
            continue
        for a in range(n):
            D = tuple(sorted({x % n for x in pattern(k, a)}))
            if len(D) != k:
                continue
            key = n, orbit_key(D, n, (1, -1))
            if key not in cache:
                if monotonic() - start > 240:
                    not_run[k] += 1
                    continue
                try:
                    cache[key] = solve(n, D, 1.0)
                except TimeoutError:
                    cache[key] = None
            if cache[key] is None:
                timeouts.append((n, k, a))
            else:
                counts[k] += 1
print("sweep k<n<=32, exact equality counts by k:", dict(counts))
print("timeout parameters (n,k,a):", timeouts)
print("unattempted counts:", dict(not_run))
print("distinct solved translation/reflection classes:",
      dict(Counter(len(key[1]) for key, v in cache.items() if v is not None)))
```
