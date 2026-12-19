```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from importlib.util import find_spec
from shutil import which
from time import monotonic
import networkx as nx
import numpy as np

# First order-22 branches: the exterior of a maximum-degree vertex v.
# A component R that survives parking v must resist two cops in R. Moreover,
# each neighbor x of v that touches R must preserve resistance when the cops
# can use R+x but the robber is confined to R. No guessing edges outside R.
start = monotonic()
print("engines", {x: which(x) for x in ("geng", "nauty-geng", "g++")},
      {x: bool(find_spec(x)) for x in ("pynauty", "igraph")}, flush=True)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def add(A, s):
    n = len(A)
    return tuple(a | (((s >> i) & 1) << n) for i, a in enumerate(A)) + (s,)

def trap2(A, nr):
    # Ordered cop pairs, including coincidence. Robber moves stay in [0,nr).
    n = len(A)
    full = (1 << nr) - 1
    N = [a | 1 << i for i, a in enumerate(A)]
    nb = [list(bits(z)) for z in N]
    guards = np.array([s & full for s in N], dtype=np.int32)
    T = full & ~(guards[:, None] | guards[None, :])
    def table(indices):
        t = [0]
        for j in indices:
            t += [a | (N[j] & full) for a in t]
        return np.array(t, dtype=np.int32)
    cut = min(nr, 7)
    lo, hi = table(range(cut)), table(range(cut, nr))
    while True:
        reply = lo[T & ((1 << cut) - 1)] | hi[T >> cut]
        # Universal intersection over the two independent cop moves.
        U = np.array([np.bitwise_and.reduce(reply[q], axis=0) for q in nb])
        V = T & np.array([np.bitwise_and.reduce(U[:, q], axis=1) for q in nb]).T
        if np.array_equal(T, V):
            assert bool(T.any()) == bool(T.all())  # connected cop movement graph
            return bool(T.any())
        T = V

# Independent, exhaustive high-degree branches; no appeal to the order-21 log.
atlas = Counter()
for H in nx.graph_atlas_g():
    m = len(H)
    if not m or not nx.is_connected(H):
        continue
    A = tuple(sum(1 << j for j in H[i]) for i in range(m))
    assert not trap2(A, m)
    atlas[m] += 1
print("DONE exterior components of order <=7", sorted(atlas.items()),
      "all two-cop-win; excludes (n,Delta) whenever n-1-Delta<=7", flush=True)

# For the next branches label the Petersen core by lexicographic two-subsets.
# Enumerate ALL exterior components R containing that induced core with
# zero, one or two arbitrary extra vertices, not just twin extensions.
pairs = list(combinations(range(5), 2))
P = tuple(sum(1 << j for j, b in enumerate(pairs) if not set(a) & set(b))
          for a in pairs)
assert trap2(P, 10)
autos = []
for pi in permutations(range(5)):
    f = [pairs.index(tuple(sorted((pi[i], pi[j])))) for i, j in pairs]
    autos.append([sum(1 << f[i] for i in bits(s)) for s in range(1024)])
rep = [min(f[s] for f in autos) for s in range(1024)]

# Truth table of forbidden traces on the old vertices when a new vertex
# completes an induced P6, or starts an induced P5 (v supplies its prefix).
motifs = {}
for h in (4, 5):
    idx = {p: j for j, p in enumerate(combinations(range(h), 2))}
    D = {}
    for q in permutations(range(h + 1)):
        if h == 4 and q[0] != h:
            continue
        e = s = 0
        for a, b in zip(q, q[1:]):
            a, b = sorted((a, b))
            if b == h:
                s |= 1 << a
            else:
                e |= 1 << idx[a, b]
        D.setdefault(e, set()).add(s)
    motifs[h] = D

@lru_cache(None)
def tables(n):
    allm = (1 << (1 << n)) - 1
    ones = [allm // ((1 << (1 << i)) + 1) << (1 << i) for i in range(n)]
    return allm, ones

@lru_cache(None)
def rows(n, h):
    return [(u, tuple((i, 1 << j) for i, j in combinations(u, 2)))
            for u in combinations(range(n), h)]

@lru_cache(maxsize=60000)
def banned(n, u, e):
    allm, ones = tables(n)
    out = 0
    for s in motifs[len(u)][e]:
        b = allm
        for j, i in enumerate(u):
            b &= ones[i] if (s >> j) & 1 else allm ^ ones[i]
        out |= b
    return out

def allowed(A, sizes, initial=None):
    n = len(A)
    ok = tables(n)[0] if initial is None else initial
    for h in sizes:
        for u, edges in rows(n, h):
            e = sum(1 << j for j, (i, b) in enumerate(edges) if A[i] & b)
            if e in motifs[h]:
                ok &= ~banned(n, u, e)
                if not ok:
                    return 0
    return ok

def noncop_component(A, exterior):
    # If all components are dismantlable, a cop parked at x and one roaming
    # cop win within R. Only adjacent closed-neighborhood folds are used here.
    while exterior:
        part = exterior & -exterior
        while True:
            new = part
            for i in bits(part):
                new |= A[i] & exterior
            if new == part:
                break
            part = new
        exterior ^= part
        while part & (part - 1):
            fold = next((i for i in bits(part) if any(
                not ((A[i] | 1 << i) & part & ~(A[j] | 1 << j))
                for j in bits(A[i] & part))), None)
            if fold is None:
                return True
            part ^= 1 << fold
    return False

def process(A, key, stat, live):
    m = len(A)
    stat["presentations"] += 1
    if not trap2(A, m):
        return
    stat["two-cop-resistant"] += 1
    # For n<=22 with this component, Delta<=21-m. Degree need not be
    # attained inside R, and other exterior components are not assumed absent.
    cap = 21 - m
    if max(map(int.bit_count, A)) > cap:
        return
    masks = []
    full = (1 << m) - 1
    for s in bits(allowed(A, (4, 5)) & ~1):
        if 1 + s.bit_count() > cap or any(A[i].bit_count() >= cap for i in bits(s)):
            continue
        if noncop_component(A, full ^ s) and trap2(add(A, s), m):
            masks.append(s)
    if not masks:
        return
    stat["has-access-mask"] += 1
    weak = [(i, j) for i in range(m) for j in range(m) if i != j
            and not (A[i] & ~(A[j] | 1 << j))]
    # A missing internal witness can ONLY be supplied by a neighbor of v.
    if any(not any((s >> i) & 1 and not (s >> j) & 1 for s in masks)
           for i, j in weak):
        return
    stat["witness-compatible"] += 1
    live.append((key, masks))

baseok = allowed(P, (5,))
first = [s for s in bits(baseok) if rep[s] == s]
print("Petersen extension orbits", first, flush=True)
for extra in range(3):
    st, live = Counter(), []
    if extra == 0:
        process(P, (), st, live)
    else:
        for a in first:
            A = add(P, a)
            if extra == 1:
                if a:
                    process(A, (a,), st, live)
                continue
            stab = [f for f in autos if f[a] == a]
            ok = allowed(A, (5,))
            for s in bits(ok):
                b, ab = s & 1023, s >> 10
                if rep[b] < a or b != min(f[b] for f in stab):
                    continue
                if rep[b] == a and any(f[b] == a and f[a] < b for f in autos):
                    continue
                if not (a or b) or (not ab and not (a and b)):
                    continue
                process(add(A, s), (a, b, ab), st, live)
            if monotonic() - start > 240:
                print("PARTIAL m=12; completed first-mask branches through", a,
                      "pending", [x for x in first if x > a], dict(st),
                      "live", live[:12], flush=True)
                break
        else:
            print("DONE Petersen-rooted m", 10 + extra, dict(st),
                  "live count", len(live), "first records", live[:12], flush=True)
            continue
        break
    print("DONE Petersen-rooted m", 10 + extra, dict(st),
          "live count", len(live), "first records", live[:12], flush=True)
```
