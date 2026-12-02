```python
from bisect import bisect_left
from collections import Counter, deque

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    for d in (1, 2, 4, 8, 16, 32):
        x ^= x >> d
    return x

def rotations(x, n):
    mask = (1 << n) - 1
    for _ in range(n):
        yield x
        x = ((x << 1) & mask) | (x >> (n - 1))

def minimum(x, n):
    return min(map(rank, rotations(x, n)))

def successor_at_least(T, n):
    # Forbid the Gray prefix witnessing the first rank digit below T.
    # Trie insertion order and breadth-first failure links are deterministic.
    tr, bad = [[-1, -1]], [False]
    prefix = []
    parity = 0
    for j in range(n - 1, -1, -1):
        q = (T >> j) & 1
        if q:
            u = 0
            for b in (*prefix, parity):
                if tr[u][b] == -1:
                    tr[u][b] = len(tr)
                    tr.append([-1, -1])
                    bad.append(False)
                u = tr[u][b]
            bad[u] = True
        prefix.append(parity ^ q)
        parity = q

    fail = [0] * len(tr)
    queue = deque()
    for b in (0, 1):
        v = tr[0][b]
        if v == -1:
            tr[0][b] = 0
        else:
            queue.append(v)
    while queue:
        u = queue.popleft()
        bad[u] |= bad[fail[u]]
        for b in (0, 1):
            v = tr[u][b]
            f = tr[fail[u]][b]
            if v == -1:
                tr[u][b] = f
            else:
                fail[v] = f
                queue.append(v)

    good = [u for u in range(len(tr)) if not bad[u]]
    m = len(good)
    idx = {u: i for i, u in enumerate(good)}
    step = [[idx.get(tr[u][b], m) for u in good] + [m] for b in (0, 1)]
    pairs = list(zip(*step))

    # reach[l][u] contains exactly the states reachable in l letters from u.
    reach = [[1 << u for u in range(m)] + [0]]
    for _ in range(n):
        p = reach[-1]
        reach.append([p[v] | p[w] for v, w in pairs])
    live = [(u, 1 << u) for u in range(m) if reach[n][u] & (1 << u)]
    if not live:
        return None, None

    # Keep (current state, bit for the starting state); require exact closure.
    # At every chosen 1, retain the number of viable starts before trying 0.
    rejected = []
    r = parity = 0
    for left in range(n - 1, -1, -1):
        p = reach[left]
        for q in (0, 1):
            d = step[q ^ parity]
            nxt = [(d[u], s) for u, s in live if p[d[u]] & s]
            if nxt:
                break
            if q == 0:
                rejected.append((n - left, len(live)))
        assert nxt
        live, parity, r = nxt, q, (r << 1) | q
    return r, (m, tuple(rejected))

# Check the cyclic oracle, including empty feasible sets and constant endpoints.
for n in range(3, 9):
    minima = sorted({minimum(x, n) for x in range(1 << n)})
    for T in range(1 << n):
        i = bisect_left(minima, T)
        assert successor_at_least(T, n)[0] == (minima[i] if i < len(minima) else None)

for n in (47, 53, 61):
    mask = (1 << n) - 1
    sources = {}
    for k in range(1, n):
        w = 0
        for i in range(n):
            w = (w << 1) | (((i + 1) * k) // n - (i * k) // n)
        for i in range(-1, n):
            y = w if i == -1 else w ^ (1 << (n - 1 - i))
            if y not in (0, mask):
                sources.setdefault(minimum(y, n), (k, i))

    outcomes, distances = Counter(), Counter()
    largest = None
    for a, origin in sorted(sources.items()):
        s, cert = successor_at_least(a + 1, n)
        assert s is not None and a < s and minimum(gray(s), n) == s
        x, y = gray(a), gray(s)
        hd = (x ^ y).bit_count()
        rd = min((x ^ z).bit_count() for z in rotations(y, n))
        distances[hd, rd] += 1
        outcomes["terminal_to_constant" if y == mask else "internal"] += 1
        outcomes["unit_rank_gap" if s == a + 1 else "nonunit_rank_gap"] += 1
        if largest is None or s - a > largest[0]:
            largest = (s - a, a, s, origin, hd, rd)
        if hd != 1:
            M = [(rank(z), minimum(z, n)) for i in range(n)
                 if (z := x ^ (1 << i)) not in (0, mask)]
            G = min((v for _, v in M if v > a), default=None)
            H = min((v for u, v in M if u == v and v > a), default=None)
            print("HIT n,k/i,a,s,x,y,G,H,displayed,rotational,DP_trace",
                  n, origin, a, s, format(x, f"0{n}b"), format(y, f"0{n}b"),
                  G, H, hd, rd, cert, flush=True)
    print("n", n, "sources", len(sources), "actual_successors", dict(outcomes),
          "distances(displayed,rotational)", dict(distances),
          "largest_gap_including_terminal(gap,a,s,origin,hd,rd)", largest, flush=True)
```
