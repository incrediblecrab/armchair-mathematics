```python
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
from math import comb

def tree(m, j, h):
    parent = [-1, 0, 0]  # hub 0, then its two leaves
    def path(v, length):
        for _ in range(length):
            parent.append(v)
            v = len(parent) - 1
        return v
    for A, stem in ((6*m, j), (6*m-2, h)):
        fork = path(0, stem)
        path(fork, 3)
        path(fork, A-stem-3)
    return parent

def children(parent):
    ch = [[] for _ in parent]
    for v in range(1, len(parent)):
        ch[parent[v]].append(v)
    return ch

def cut_type(parent, mask):
    sizes = [1] * len(parent)
    closed = []
    for v in range(len(parent)-1, 0, -1):
        if mask & (1 << (v-1)):
            closed.append(sizes[v])
        else:
            sizes[parent[v]] += sizes[v]
    return tuple(sorted(closed + [sizes[0]]))

def marked_groups(parent, A):
    n = len(parent)
    k = (n-3)//2
    adj = children(parent)
    for v in range(1, n):
        adj[v].append(parent[v])
    marks = []
    for root in range(n):
        order = [root]
        pred = {root: -1}
        for v in order:
            for w in adj[v]:
                if w != pred[v]:
                    pred[w] = v
                    order.append(w)
        sizes = [1] * n
        for v in reversed(order[1:]):
            sizes[pred[v]] += sizes[v]
        eligible = sum(sizes[v] % 2 == 0 for v in order[1:])
        isolate = all(sizes[w] % 2 == 0 for w in adj[root])
        marks.append((-1)**(k+eligible) * (1 - 2**len(adj[root]) * isolate))
    return (sum(marks[:3]), sum(marks[3:3+A]), sum(marks[3+A:]))

def brick_coefficient(ch):
    # Theorem 4.1: each even component contributes -2; the unique
    # odd component contributes its order if >= 3, otherwise zero.
    dp = {}
    for v in reversed(range(len(ch))):
        D = {(1, 0): 1}
        for w in ch[v]:
            N = defaultdict(int)
            for (a, i), x in D.items():
                for (b, j), y in dp[w].items():
                    t = i+j
                    if t > 1:
                        continue
                    N[a+b, t] += x*y
                    if b % 2 == 0:
                        N[a, t] -= 2*x*y
                    elif b >= 3 and t == 0:
                        N[a, 1] += b*x*y
            D = N
        dp[v] = D
    total = sum(x*(-2 if a % 2 == 0 else a)
                for (a, i), x in dp[0].items()
                if i + a % 2 == 1 and a != 1)
    return (-1)**((len(ch)-3)//2) * total

def parts(n, lo=2):
    if n == 0:
        yield ()
    for a in range(lo, n+1):
        for rest in parts(n-a, a):
            yield (a,) + rest

def witness(ch, target):
    # Encode closed multiplicities in digits wide enough that adding
    # two states and one more component cannot carry between digits.
    inc, valid, place, full = {}, {0}, 1, 0
    for a, c in sorted(Counter(target).items()):
        inc[a] = place
        valid = {s+i*place for s in valid for i in range(c+1)}
        full += c*place
        place *= 2*c+2
    dp = {}
    for v in reversed(range(len(ch))):
        D = {(1, 0): 0}  # (open order, closed multiset) -> cut mask
        for w in ch[v]:
            N = {}
            edge = 1 << (w-1)
            for (a, s), x in D.items():
                for (b, t), y in dp[w].items():
                    u = s+t
                    if u not in valid:
                        continue
                    if a+b <= target[-1]:
                        N.setdefault((a+b, u), x | y)
                    if b in inc and u+inc[b] in valid:
                        N.setdefault((a, u+inc[b]), x | y | edge)
            D = N
        dp[v] = D
    for (a, s), mask in dp[0].items():
        if a in inc and s+inc[a] == full:
            return mask
    return None

for m in (2, 3):
    n = 12*m+1
    targets = sorted(parts(n), key=lambda p: (
        len(p), p != (9, 9, 19), len(set(p)), -p[0], p))
    tally = Counter()
    for j in (1, 3, 5, 7):
        for h in (1, 3, 5, 7):
            if min(6*m-j-3, 6*m-2-h-3) < 2:
                continue
            parent = tree(m, j, h)
            ch = children(parent)
            groups = marked_groups(parent, 6*m)
            coef = brick_coefficient(ch)
            assert sum(groups) == coef
            label = f"m={m} stems=({j},{h}) coefficient={coef:+d}"
            if (m, j, h) == (3, 7, 1):
                assert groups == (3, -4, 16)
                print("seed marked groups:", groups)
            splits = {cut_type(parent, 1 << i)[0] for i in range(n-1)}
            missing = sorted(set(range(1, n//2+1)) - splits)
            if missing:
                print(label, "missing two-part smaller sides:", missing)
                tally["two-part rejection"] += 1
                continue
            cert = {}
            for p in targets:
                mask = witness(ch, p)
                if mask is None:
                    r = len(p)-1
                    msg = ""
                    if comb(n-1, r) <= 100000:
                        count = sum(
                            cut_type(parent, sum(1 << i for i in cuts)) == p
                            for cuts in combinations(range(n-1), r))
                        assert count == 0
                        msg = f"; independently checked all {comb(n-1,r)} cut sets"
                    print(label, f"missing {p}{msg}")
                    tally["later rejection"] += 1
                    break
                assert cut_type(parent, mask) == p
                cert[p] = mask
            else:
                digest = sha256("".join(f"{p}:{cert[p]}\n" for p in sorted(cert))
                                .encode("ascii")).hexdigest()
                print(label, f"CPET; {len(cert)} verified no-singleton witnesses;",
                      "certificate SHA256", digest)
                tally["CPET"] += 1
    print("summary", m, dict(tally), flush=True)
```
