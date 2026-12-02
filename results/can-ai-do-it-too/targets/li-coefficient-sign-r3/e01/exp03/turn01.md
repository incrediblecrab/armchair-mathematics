```python
from collections import Counter
from hashlib import sha256

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for a in range(lo, n + 1):
        for rest in partitions(n - a, a):
            yield (a,) + rest

# Seven bits per part size: no digit can carry, since n <= 38.
unit = [0] + [1 << (7 * i) for i in range(38)]

def encode(t):
    return sum(unit[a] for a in t)

def restriction(t):
    m = t[-1]
    guard = sum(64 * unit[a] for a in range(1, m + 1))
    bias = sum(63 * unit[a] for a in range(1, m + 1)) - encode(t)
    return m, guard, bias, frozenset(t), encode(t)

def root_tree(edges):
    n = len(edges) + 1
    adj = [[] for _ in range(n)]
    for i, (v, w) in enumerate(edges):
        adj[v].append((w, 1 << i))
        adj[w].append((v, 1 << i))
    order = []
    def visit(v, parent):
        children = [(w, bit) for w, bit in adj[v] if w != parent]
        for w, _ in children:
            visit(w, v)
        order.append((v, children))
    visit(n - 1, -1)
    assert len(order) == n
    return order

def cut_dp(tree, limit=None):
    n = len(tree)
    if limit is None:
        top, guard, bias, allowed, target = n, 0, 0, range(1, n + 1), None
    else:
        top, guard, bias, allowed, target = limit
    tables = {}
    for v, children in tree:
        states = {(1, 0): 0}
        for w, bit in children:
            child = tables.pop(w)
            nxt = {}
            for (a, x), cut1 in states.items():
                for (b, y), cut2 in child.items():
                    z = x + y
                    if guard & (z + bias):
                        continue
                    mask = cut1 | cut2
                    if a + b <= top:
                        nxt.setdefault((a + b, z), mask)
                    if b in allowed:
                        closed = z + unit[b]
                        if not (guard & (closed + bias)):
                            nxt.setdefault((a, closed), mask | bit)
            states = nxt
        tables[v] = states
    if limit is not None:
        return next((mask for (a, z), mask in states.items()
                     if z + unit[a] == target), None)
    out = {}
    for (a, z), mask in states.items():
        out.setdefault(z + unit[a], mask)
    return out

# Independently recover the actual component orders of a cut.
def cut_type(edges, mask):
    n = len(edges) + 1
    parent = list(range(n))
    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x
    for i, (a, b) in enumerate(edges):
        if not ((mask >> i) & 1):
            parent[root(a)] = root(b)
    return tuple(sorted(Counter(root(v) for v in range(n)).values()))

def quotient(A, B):
    edges = []
    for length in (1, A, B):
        p = 0
        for _ in range(length):
            v = len(edges) + 1
            edges.append((p, v))
            p = v
    return edges

def lift(edges, kink):
    q = len(edges) + 1
    pairs = [(2*v, 2*v + 1) for v in range(q)]
    return pairs + [(2*p + int(p not in (0, kink)), 2*v) for p, v in edges]

for q in (11, 13, 17, 19):
    qt = list(partitions(q))
    types = list(partitions(2*q))
    odd = sorted((t for t in types if any(a % 2 for a in t)),
                 key=lambda t: (t[-1] - t[0], len(set(t)), -t[0], t))
    screen = [(t, restriction(t)) for t in odd
              if t[-1] - t[0] <= 1 or len(t) == 2
              or (t[0] >= 2 and len(set(t)) == 2)]
    failures, examples = Counter(), {}
    cases = winners = full_scans = 0
    for A in range(1, (q - 2)//2 + 1):
        B = q - 2 - A
        Q = quotient(A, B)
        qw = cut_dp(root_tree(Q))
        assert len(qw) == len(qt)
        assert all(cut_type(Q, qw[encode(t)]) == t for t in qt)
        for kink in sorted({p for p, _ in Q if p != 0}):
            cases += 1
            E = lift(Q, kink)
            deg = Counter(v for edge in E for v in edge)
            assert [v for v in deg if deg[v] == 4] == [0] and max(deg.values()) == 4
            assert sum(deg[a+b] == 1 for a, b in E if 0 in (a, b)) == 1
            tree = root_tree(E)
            missing = None
            for t, lim in screen:
                mask = cut_dp(tree, lim)
                if mask is None:
                    missing = t
                    break
                assert cut_type(E, mask) == t
            if missing is None:
                full_scans += 1
                w = cut_dp(tree)
                missing = next((t for t in odd if encode(t) not in w), None)
                if missing is None:
                    cert = {t: w[encode(t)] for t in odd}
                    for t in qt:
                        cert[tuple(2*a for a in t)] = qw[encode(t)] << q
                    assert len(cert) == len(types) == len(w)
                    assert all(cut_type(E, cert[t]) == t for t in types)
                    winners += 1
                    width = (len(E) + 7)//8
                    digest = sha256(b''.join(cert[t].to_bytes(width, 'little')
                                             for t in sorted(types))).hexdigest()
                    print("COUNTEREXAMPLE", (q, A, B, kink), "edges", E,
                          "verified odd/even/total", len(odd), len(qt), len(cert),
                          "witness SHA256", digest, flush=True)
            if missing is not None:
                failures[missing] += 1
                examples.setdefault(missing, (A, B, kink))
    assert cases == ((q - 2)//2)*(q - 4) == winners + sum(failures.values())
    print("q", q, "quotients", (q - 2)//2, "types per quotient", len(qt),
          "lifts", cases, "full scans", full_scans, "CPET lifts", winners,
          flush=True)
    for t, count in failures.items():
        print("  missing", dict(sorted(Counter(t).items())), "excludes", count,
              "first (A,B,kink)", examples[t])
```
