```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb

# Find the first *integer coloring coefficient* that separates each swap.
# Through weight D, the stable specialization uses only colors 0,...,D.
D, max_order = 64, 54
width = comb(D + max_order - 1, max_order - 1).bit_length() + 1
digit = (1 << width) - 1
mask = (1 << (width * (D + 1))) - 1

def hub(*children):
    return tuple(sorted(children))

@cache
def series(t):
    # Digit d of v[c] counts weight-d colorings with root color c.
    v = [1 << (width * c) for c in range(D + 1)]
    for u in t:
        row, total = series(u)
        v = [(x * (total - y)) & mask for x, y in zip(v, row)]
    return v, sum(v) & mask

@cache
def order(t):
    return 1 + sum(map(order, t))

def code(t):
    return '(' + ''.join(code(u) for u in t) + ')'

def parse(s):
    stack = []
    for ch in s:
        if ch == '(':
            stack.append([])
        else:
            t = hub(*stack.pop())
            if stack:
                stack[-1].append(t)
    assert not stack and code(t) == s
    return t

def half(c, bundle):
    return hub(*c, *bundle)

@cache
def K(c, bundle):
    return series(half(c, bundle))[1]

def first(x, y):
    z = x ^ y
    return None if not z else ((z & -z).bit_length() - 1) // width

def split(c, e, P, Q):
    left = K(c, P) * K(e, Q) & mask
    right = K(c, Q) * K(e, P) & mask
    return first(left, right)

def witness(c, e, P, Q):
    cp, cq, ep, eq = half(c, P), half(c, Q), half(e, P), half(e, Q)
    x, y = series(hub(*cp, eq))[1], series(hub(*cq, ep))[1]
    d = split(c, e, P, Q)
    assert d is not None and d == first(x, y)
    assert (x-y-K(c,P)*K(e,Q)+K(c,Q)*K(e,P)) & mask == 0
    return (order(cp) + order(eq), code(c), code(e),
            tuple(map(code, P)), tuple(map(code, Q)),
            d, (x >> (width*d)) & digit, (y >> (width*d)) & digit)

# Enumerate rooted types by removing their last (largest-ID) child.
kids, size = [()], [1]
lo, hi = {1:0}, {1:1}
for n in range(2, 16):
    lo[n] = len(kids)
    for s in range(1, n):
        for t in range(lo[n-s], hi[n-s]):
            lower = max(lo[s], kids[t][-1] if kids[t] else 0)
            for u in range(lower, hi[s]):
                kids.append(kids[t] + (u,))
                size.append(n)
    hi[n] = len(kids)
idx = {c:t for t,c in enumerate(kids)}
assert len(idx) == len(kids) == 141083

@cache
def tree(t):
    return hub(*(tree(u) for u in kids[t]))

@cache
def free(t):
    if not kids[t] or 2*size[kids[t][-1]] < size[t]:
        return t
    u = kids[t][-1]
    v = idx[kids[t][:-1]]
    moved = idx[tuple(sorted(kids[u]+(v,)))]
    return min(t,moved) if 2*size[u] == size[t] else free(moved)

leaf = ()
ends = [None, leaf]
for n in range(2, 13):
    ends.append(hub(ends[-1]))
mid3 = hub(leaf, leaf)
P, Q = (ends[3], hub(leaf, leaf, leaf)), (mid3, hub(mid3))

def record(hist, best, c, e, a, b):
    d = split(c, e, a, b)
    hist[d] += 1
    if d is not None and (best is None or d > best[0]):
        return (d, (c, e, a, b))
    return best

print("bundle: m, pairs, first differing weight histogram", flush=True)
bundle_best = None
for m in range(3, 10):
    contexts = [tree(t) for t in range(lo[m+1], hi[m+1])
                if all(size[u] <= 5 for u in kids[t])]
    hist = Counter()
    for c, e in combinations(contexts, 2):
        bundle_best = record(hist, bundle_best, c, e, P, Q)
    print(m, sum(hist.values()), dict(hist), flush=True)
print("most delayed bundle witness (n,C,E,P,Q,d,[q^d]before,[q^d]after):",
      witness(*bundle_best[1]), flush=True)

paths = []
for n in range(1, 13):
    for r in range((n-1)//2 + 1):
        paths.append((hub(*(ends[k] for k in (r,n-1-r) if k)),))
sites = []
for n in range(1,16):
    g = defaultdict(list)
    for t in range(lo[n],hi[n]):
        g[free(t), tuple(sorted(free(u) for u in kids[t]))].append(t)
    for group in g.values():
        sites.extend((tree(c),tree(e)) for c,e in combinations(group,2))
assert len(sites) == 8 and len(paths) == 42
hist, at28, best = Counter(), Counter(), None
for c,e in sites:
    for a,b in combinations(paths,2):
        best = record(hist, best, c,e,a,b)
        if 2*order(c)+order(a[0])+order(b[0]) == 28:
            at28[split(c,e,a,b)] += 1
print("deletion-site path swaps: total, histogram, order-28 histogram:",
      sum(hist.values()), dict(hist), dict(at28), flush=True)
print("most delayed deletion-site witness:", witness(*best[1]), flush=True)

# The first q=3 modular tie in the pooled bundle search from turn 3.
c = parse('((((((()))))((()()))()())())')
e = parse('(((((((((())(())())()))))())))')
print("first pooled bundle q=3 tie, integer coefficient witness:",
      witness(c,e,P,Q), flush=True)
```
