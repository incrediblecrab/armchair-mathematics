```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import numpy as np
import sympy as sp

def parents(profile, delta):
    p, start = [-1], 0
    for j, width in enumerate(profile[1:]):
        cap = delta if j == 0 else delta - 1
        assert 0 < width <= cap * profile[j]
        p.extend(start + i // cap for i in range(width))
        start += profile[j]
    return p

def check_cross_level_formula():
    delta, h, t = 3, 3, sp.Integer(7)
    p = parents((1, 3, 6, 12), delta)
    paths = [()]
    for i in range(1, len(p)):
        paths.append(paths[p[i]] + (i,))
    depth = list(map(len, paths))
    n = len(p)
    K = sp.Matrix(n, n, lambda i, j: len(set(paths[i]) & set(paths[j])))
    D = sp.Matrix(n, n, lambda i, j: depth[i] + depth[j] - 2*K[i, j])
    Ainv = (t*sp.eye(n) + 2*K).inv()
    R = (t*sp.eye(n) - D).inv()
    pivot = {h: t + 2}
    for j in range(h - 1, 0, -1):
        pivot[j] = 2 + delta*t - (delta-1)*t**2/pivot[j+1]
    def e(j, i):
        return sp.prod(t/pivot[r] for r in range(j+1, i+1))
    correction = {}
    for u in range(n):
        for v in range(n):
            i, k = depth[u], depth[v]
            g = sum(e(j, i)*e(j, k)/pivot[j] for j in range(1, int(K[u, v])+1))
            assert Ainv[u, v] == int(u == v)/t - 2*g/t
            value = R[u, v] - Ainv[u, v]
            assert value == correction.setdefault((i, k), value)
    print("Exact inverse identities:", n*n, "entries; pivots:",
          [pivot[j] for j in range(1, h+1)],
          "; depth-1 coefficient for depths 2,3:", 2*e(1,2)*e(1,3)/(t*pivot[1]),
          flush=True)

check_cross_level_formula()

N, DELTA = 77, 4
B = DELTA - 1
C = (1, 4, 12, 36, 24)
pc = parents(C, DELTA)

def subtree_sums(p, x):
    s = list(x)
    for v in range(len(p)-1, 0, -1):
        s[p[v]] += s[v]
    return s

def distance_times(p, x):
    s = subtree_sums(p, x)
    y = [sum(s[1:])] + [0]*(len(p)-1)
    for v in range(1, len(p)):
        y[v] = y[p[v]] + s[0] - 2*s[v]
    return y

def wiener(p):
    n = len(p)
    return sum(s*(n-s) for s in subtree_sums(p, [1]*n)[1:])

def bounds(p, k):
    x = [1]*len(p)
    for _ in range(k):
        x = distance_times(p, x)
    y = distance_times(p, x)
    ratios = [Fraction(a, b) for a, b in zip(y, x)]
    return min(ratios), max(ratios)

uc = bounds(pc, 3)[1]
cut = (N*uc.numerator)//(2*uc.denominator)
print("C:", C, "W =", wiener(pc), "U_3 =", uc, "integer W cutoff =", cut, flush=True)

# Exact minimum W over extensions of a partial prefix. Every nonroot
# subtree of size s pays s*(N-s) for its incoming edge; the root pays zero.
# The frontier may grow arbitrarily, a relaxation of the remaining prefix
# constraints. A bound above cut therefore excludes only profiles with W>cut.
f = [s*(N-s) for s in range(N+1)]
opt, pair = [0]*(N+1), [0]*(N+1)
for s in range(1, N+1):
    opt[s] = f[s] + min(opt[i]+pair[s-1-i] for i in range(s))
    pair[s] = min(opt[i]+opt[s-i] for i in range(s+1))

INF = 10**8
wild = np.array([INF]+opt[1:], dtype=np.int64)
unit = np.array([0]+[INF]*N, dtype=np.int64)
edge = np.array(f, dtype=np.int64)
idx = np.arange(N+1)
diff = idx[:, None] - idx[None, :]
diff[diff < 0] = N+1

def convolution(a, b):
    ext = np.append(b, INF)
    return np.minimum(INF, (a[None, :] + ext[diff]).min(axis=1))

@lru_cache(maxsize=12000)
def forest_cost(children):
    if not children:
        return unit
    if len(children) == 1:
        return tree_cost(children[0])
    return convolution(forest_cost(children[:-1]), tree_cost(children[-1]))

@lru_cache(maxsize=12000)
def tree_cost(shape):
    if shape is None:
        return wild
    a = forest_cost(shape)
    result = np.empty(N+1, dtype=np.int64)
    result[0] = INF
    result[1:] = np.minimum(INF, edge[1:] + a[:-1])
    return result

def extension_minimum(profile):
    row = [None]*profile[-1]
    for j in range(len(profile)-2, -1, -1):
        cap = DELTA if j == 0 else B
        row = [tuple(row[i*cap:(i+1)*cap]) for i in range(profile[j])]
    return int(tree_cost(row[0])[N])

@lru_cache(None)
def number_of_completions(last, remaining):
    if remaining == 0:
        return 1
    return sum(number_of_completions(w, remaining-w)
               for w in range(1, min(B*last, remaining)+1))

def unrooted_key(p):
    n = len(p)
    adj = [[] for _ in p]
    for v in range(1, n):
        adj[v].append(p[v])
        adj[p[v]].append(v)
    s = subtree_sums(p, [1]*n)
    center, = [v for v in range(n)
               if 2*max([n-s[v]]+[s[u] for u in adj[v] if p[u] == v]) < n]
    def encode(v, parent):
        return "(" + "".join(sorted(encode(u, v) for u in adj[v] if u != parent)) + ")"
    return encode(center, -1)

stats, heights = Counter(), Counter()
classes = {}
def visit(profile, remaining):
    stats["visited"] += 1
    if remaining:
        if extension_minimum(profile) > cut:
            stats["excluded"] += number_of_completions(profile[-1], remaining)
            return
        for w in range(min(B*profile[-1], remaining), 0, -1):
            visit(profile+(w,), remaining-w)
        return
    p = parents(profile, DELTA)
    W = wiener(p)
    if W > cut:
        stats["excluded"] += 1
        return
    assert 2*W <= N*uc
    stats["surviving profiles"] += 1
    heights[len(profile)-1] += 1
    key = unrooted_key(p)
    old, count = classes.get(key, (profile, 0))
    representative = min((old, profile), key=lambda q: (len(q), tuple(-i for i in q)))
    classes[key] = (representative, count+1)

total = number_of_completions(DELTA, N-1-DELTA)
print("Feasible profile count:", total, flush=True)
visit((1, DELTA), N-1-DELTA)
assert stats["excluded"] + stats["surviving profiles"] == total
ckey = unrooted_key(pc)
print("Enumeration:", dict(stats), "survivors by height:", sorted(heights.items()),
      "unrooted prefix classes:", len(classes), "profiles giving C:", classes[ckey][1],
      flush=True)

rows, outcomes = [], Counter()
for key, (profile, count) in classes.items():
    if key == ckey:
        continue
    p = parents(profile, DELTA)
    l3, u3 = bounds(p, 3)
    for k in (3, 6, 12, 24, 48, 96):
        lo, hi = (l3, u3) if k == 3 else bounds(p, k)
        cl, cu = bounds(pc, k)
        if lo > cu:
            outcomes[("above", k)] += 1
            break
        if hi < cl:
            outcomes[("below", k)] += 1
            print("COUNTEREXAMPLE:", profile, "U(T) =", hi, "< L(C) =", cl, flush=True)
            break
    else:
        outcomes[("unresolved", 96)] += 1
        print("Unresolved:", profile, flush=True)
    lo, hi = bounds(p, 12)
    rows.append((lo, hi, profile, wiener(p), l3))

print("Comparisons by class and first separating power:", dict(outcomes))
if rows:
    best = min(rows, key=lambda row: row[1])
    contenders = [row for row in rows if row[0] <= best[1]]
    print("Minimum rival L_3:", min(row[4] for row in rows))
    print("Closest surviving non-C prefix candidates:", len(contenders))
    cl, cu = bounds(pc, 48)
    scale = 10**12
    def grid(a, b):
        return (a.numerator*scale//a.denominator, -((-b.numerator*scale)//b.denominator))
    print("C interval numerators over 10^12:", grid(cl, cu))
    for _, _, profile, W, _ in contenders:
        lo, hi = bounds(parents(profile, DELTA), 48)
        print("Profile:", profile, "W:", W, "rho numerators:", grid(lo, hi),
              "gap numerators:", grid(lo-cu, hi-cl))
```
