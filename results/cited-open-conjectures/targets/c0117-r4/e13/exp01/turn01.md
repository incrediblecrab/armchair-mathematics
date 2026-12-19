```python
from collections import defaultdict, deque
from itertools import permutations
from bisect import bisect_left
from math import factorial, gcd
from fractions import Fraction

N = 34

def parents(a):
    for i, x in enumerate(a):
        if i + 1 == len(a) or x > a[i + 1]:
            yield a[:i] + ((x - 1,) if x > 1 else ()) + a[i + 1:]

def children(a):
    for i in range(len(a)):
        if i == 0 or a[i - 1] > a[i]:
            yield a[:i] + (a[i] + 1,) + a[i + 1:]
    yield a + (1,)

f = [{(): 1}]
h = [{0: 1}]
byheight = [defaultdict(list)]
for d in range(1, N + 2):
    row = defaultdict(int)
    for a, v in f[-1].items():
        for b in children(a):
            row[b] += v
    widths = defaultdict(int)
    heights = defaultdict(list)
    for a, v in row.items():
        widths[a[0]] += v * v
        heights[len(a)].append(a)
    assert sum(widths.values()) == factorial(d)
    f.append(dict(row))
    h.append(dict(widths))
    byheight.append(heights)

for d in range(1, 9):
    direct = defaultdict(int)
    for p in permutations(range(d)):
        tails = []
        for x in p:
            i = bisect_left(tails, x)
            if i == len(tails):
                tails.append(x)
            else:
                tails[i] = x
        direct[len(tails)] += 1
    assert dict(direct) == h[d]

identities = shapes = nonremovable = strict = 0
for d in range(1, N + 1):
    sums = defaultdict(int)
    for a, v in f[d].items():
        k = a[0]
        vp = f[d + 1][(k + 1,) + a[1:]]
        removable = len(a) == 1 or k > a[1]
        vm = f[d - 1][((k - 1,) if k > 1 else ()) + a[1:]] if removable else 0
        # v^2 times the two summands of the proposed statistic.
        sums[k] += v * ((d + 1) * v - vp) + v * max(d * vm - v, 0)
        shapes += 1
        nonremovable += not removable
    for k in range(1, d + 1):
        q = h[d + 1][k] - h[d].get(k - 1, 0)
        assert sums[k] == q, (d, k, sums[k], q)
        identities += 1
        if k < d:
            assert sums[k + 1] * h[d][k] > sums[k] * h[d][k + 1]
            strict += 1
        if (d, k) == (6, 2):
            print("example d,k,h_next,h_previous_width,h,R:",
                  d, k, h[d + 1][k], h[d][k - 1], h[d][k],
                  Fraction(q, h[d][k]))
print("identity checks, individual shapes, nonremovable shapes, strict width steps:",
      identities, shapes, nonremovable, strict, flush=True)

def hall(d, k):
    # Work in transposed coordinates. A path from alpha to beta[1:]
    # exists exactly when beta[1:] is contained in alpha.
    nodes = [a for j in range(k, d + 1) for a in byheight[j][k]]
    index = {a: i for i, a in enumerate(nodes)}
    s, t = len(nodes), len(nodes) + 1
    adj = [[] for _ in range(t + 1)]
    def edge(i, j, c):
        u = [j, c, None]
        v = [i, 0, u]
        u[2] = v
        adj[i].append(u)
        adj[j].append(v)

    left = byheight[d][k]
    right = byheight[d][k + 1]
    a_mass = sum(f[d][a] ** 2 for a in left)
    b_mass = sum(f[d][b] ** 2 for b in right)
    assert (a_mass, b_mass) == (h[d][k], h[d][k + 1])
    g = gcd(a_mass, b_mass)
    target = a_mass * (b_mass // g)
    for a in left:
        edge(s, index[a], f[d][a] ** 2 * (b_mass // g))
    for b in right:
        edge(index[b[1:]], t, f[d][b] ** 2 * (a_mass // g))
    for i, a in enumerate(nodes):
        for p in parents(a):
            if len(p) == k:
                edge(i, index[p], target + 1)

    flow = 0
    while flow < target:
        level = [-1] * len(adj)
        level[s] = 0
        queue = deque([s])
        while queue:
            i = queue.popleft()
            if level[t] >= 0 and level[i] >= level[t]:
                break
            for j, c, _ in adj[i]:
                if c and level[j] < 0:
                    level[j] = level[i] + 1
                    queue.append(j)
        if level[t] < 0:
            A = [a for a in left if level[index[a]] >= 0]
            B = [b for b in right if level[index[b[1:]]] >= 0]
            lhs = Fraction(sum(f[d][a] ** 2 for a in A), a_mass)
            rhs = Fraction(sum(f[d][b] ** 2 for b in B), b_mass)
            assert lhs > rhs
            print("HALL FAILURE (not a conjecture counterexample):", d, k,
                  "transposed source set:", A, "neighbor set:", B,
                  "normalized masses:", lhs, rhs, flush=True)
            return False
        it = [0] * len(adj)
        def send(i, limit):
            if i == t:
                return limit
            while it[i] < len(adj[i]):
                e = adj[i][it[i]]
                if e[1] and level[e[0]] == level[i] + 1:
                    v = send(e[0], min(limit, e[1]))
                    if v:
                        e[1] -= v
                        e[2][1] += v
                        return v
                it[i] += 1
            return 0
        while flow < target:
            v = send(s, target - flow)
            if not v:
                break
            flow += v
    # Break references between residual edge pairs before the next instance.
    for edges in adj:
        for e in edges:
            e[2] = None
    return True

passed = 0
for d in range(2, N + 1):
    for k in range(1, d):
        if not hall(d, k):
            raise SystemExit
        passed += 1
    if d in (24, 28, 30, 32, N):
        print("ordinary Hall: all sizes through", d, "passed;", passed,
              "adjacent-width pairs", flush=True)
```
