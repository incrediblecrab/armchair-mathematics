```python
from functools import cache
from itertools import permutations, product
from math import comb, factorial, gcd, prod

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for i in range(lo, n + 1):
        for rest in partitions(n - i, i):
            yield (i,) + rest

def simplex(r, L):
    # Vertices r*e_i; lattice sum(x) == 0 mod r; height sum(x)/r.
    s = sum(L)
    K = 2*s + 1
    ways = [1] + [0]*(r*K)
    for ell in L:
        for i in range(ell, len(ways)):
            ways[i] += ways[i-ell]
    numerator = ways[::r]
    for ell in L:
        for i in range(K, ell-1, -1):
            numerator[i] -= numerator[i-ell]
    box = [1]
    for ell in L:
        new = [0]*(len(box) + (r-1)*ell)
        for i, count in enumerate(box):
            for b in range(r):
                new[i+b*ell] += count
        box = new
    fixed = box[::r]
    assert numerator == fixed + [0]*(K+1-len(fixed))
    assert sum(fixed) == r**(len(L)-1)*gcd(r, *L)
    return fixed

tests = 0
for s in range(2, 9):
    for L in partitions(s):
        for r in range(1, 9):
            simplex(r, L)
            tests += 1
print("Simplex graded comparisons:", tests)
print("4*Delta_3, powers of (0123), box counts by height:",
      [simplex(4, L) for L in [(1,1,1,1), (4,), (2,2), (4,)]])

@cache
def cube(L):
    # Ordered marked blocks followed by an unmarked remainder.
    # A nonempty marked block B has integer mark 1,...,|B|-1.
    ans = 1
    for m in range(1, 1 << len(L)):
        block = sum(x for i, x in enumerate(L) if m >> i & 1)
        rest = tuple(x for i, x in enumerate(L) if not (m >> i & 1))
        ans += (block-1)*cube(rest)
    assert ans == factorial(len(L))*prod(L)
    return ans

def poset(edges, g):
    n = len(g)
    owner = [-1]*n
    cycles = []
    for i in range(n):
        if owner[i] == -1:
            C = []
            while owner[i] == -1:
                owner[i] = len(cycles)
                C.append(i)
                i = g[i]
            cycles.append(C)
    L = list(map(len, cycles))
    j = len(L)
    full = (1 << j)-1
    pred = [0]*j
    for u, v in edges:
        pred[owner[v]] |= 1 << owner[u]

    @cache
    def height(v):
        return 1 + max((height(u) for u, w in edges if w == v), default=0)

    color = [height(C[0]) for C in cycles]

    # Fixed lattice points at height k are multichains of k quotient ideals.
    ideals = [m for m in range(full+1)
              if all(not (m >> i & 1) or not (pred[i] & ~m) for i in range(j))]
    a = [1] + [0]*full
    N = [1]
    for k in range(1, max(j, 3)+1):
        z = a.copy()
        for i in range(j):
            b = 1 << i
            for m in range(full+1):
                if m & b:
                    z[m] += z[m ^ b]
        a = [0]*(full+1)
        for m in ideals:
            a[m] = z[m]
        N.append(sum(a))
    h = [sum((-1)**i * comb(j+1, i) * N[k-i] for i in range(k+1))
         for k in range(j+1)]
    ehrhart_trace = sum(h)*prod(L)

    # Independently count fixed decorated maximal-run patterns.
    @cache
    def runs(used, last):
        if used == full:
            return 1
        groups = {}
        for i, c in enumerate(color):
            if c != last and not (used >> i & 1) and not (pred[i] & ~used):
                groups[c] = groups.get(c, 0) | (1 << i)
        ans = 0
        for c, available in groups.items():
            block = available
            while block:
                lens = tuple(sorted(L[i] for i in range(j) if block >> i & 1))
                ans += cube(lens)*runs(used | block, c)
                block = (block-1) & available
        return ans

    assert runs(0, -1) == ehrhart_trace
    return ehrhart_trace, N

def orbit_counts(traces):
    n = len(traces)
    out = {}
    for d in range(1, n+1):
        if n % d == 0:
            rest = traces[d % n] - sum(i*v for i, v in out.items() if d % i == 0)
            assert rest >= 0 and rest % d == 0
            out[d] = rest//d
    return out

for n in (4, 6):
    # a_i < b_i and a_{i+1} < b_i; indices modulo n.
    edges = [(u, n+i) for i in range(n) for u in (i, (i+1) % n)]
    rotations = [tuple((i+k) % n for i in range(n)) +
                 tuple(n+(i+k) % n for i in range(n)) for k in range(n)]
    reflections = [tuple((k-i) % n for i in range(n)) +
                   tuple(n+(k-i-1) % n for i in range(n)) for k in range(n)]
    group = rotations + reflections
    data = [poset(edges, g) for g in group]
    tr = [x[0] for x in data]
    print(f"Crown({n}): rotations {tr[:n]}, reflections {tr[n:]},",
          "cyclic orbits by size", orbit_counts(tr[:n]))
    if n == 4:
        for k in range(4):
            O, C = set(), set()
            for x in product(range(k+1), repeat=2*n):
                if all(x[u] <= x[v] for u, v in edges):
                    O.add(x)
                if all(x[u]+x[v] <= k for u, v in edges):
                    C.add(x)
            image = {x[:n] + tuple(x[n+i]-max(x[i], x[(i+1)%n])
                                    for i in range(n)) for x in O}
            assert image == C and len(O) == len(C)
            for g, (_, N) in zip(group, data):
                assert sum(all(x[i] == x[g[i]] for i in range(2*n))
                           for x in C) == N[k]
            print(f"  k={k}: transfer bijection, {len(C)} points; all 8 fixed counts agree")

edges = [(i, i+3) for i in range(3)] + [(i+3, 6) for i in range(3)]
print("Nonpure poset (three arms meeting at 6, isolated 7), S3 traces:",
      [poset(edges, p + tuple(i+3 for i in p) + (6,7))[0]
       for p in permutations(range(3))])
```
