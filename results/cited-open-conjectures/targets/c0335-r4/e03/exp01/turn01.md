```python
from itertools import combinations_with_replacement
from fractions import Fraction

# A height-one branch is its number of surviving children. Higher branches
# are unordered tuples, so each orbit under the rooted symmetries occurs once.
def root_types(d, h):
    types = list(range(d))
    for _ in range(2, h):
        types = list(combinations_with_replacement(types, d - 1))
    return combinations_with_replacement(types, d)

def packed(d, h, k, root=True):
    if h == 1:
        return k
    b = d - 1
    cap = b ** (h - 1)
    return tuple(sorted(packed(d, h - 1, min(cap, max(0, k - i * cap)), False)
                        for i in range(d if root else b)))

def build(t):
    parent, depth = [-1], [0]
    def visit(t, v):
        for s in ([None] * t if isinstance(t, int) else t):
            u = len(parent)
            parent.append(v)
            depth.append(depth[v] + 1)
            if s is not None:
                visit(s, u)
    visit(t, 0)
    return parent, depth

def multiply(tree, x):
    # Crossing an edge adds one to distances outside the child's subtree
    # and subtracts one from distances inside it.
    p, depth = tree
    s = x.copy()
    for v in range(len(p) - 1, 0, -1):
        s[p[v]] += s[v]
    y = [sum(a*b for a, b in zip(depth, x))]
    for v in range(1, len(p)):
        y.append(y[p[v]] + s[0] - 2*s[v])
    return y

def bounds(tree, j):
    x = [1] * len(tree[0])
    for _ in range(j):
        x = multiply(tree, x)
    y = multiply(tree, x)
    ratios = [Fraction(a, b) for a, b in zip(y, x)]
    return min(ratios), max(ratios)

for d, h in [(3, 3), (3, 4), (4, 3)]:
    N = d * (d - 1)**(h - 1)
    base = len(build(packed(d, h, 0))[0])
    C = [packed(d, h, k) for k in range(N + 1)]
    cb = [bounds(build(t), 32) for t in C]
    gaps = []
    m3 = []
    for t in root_types(d, h):
        tree = build(t)
        k = len(tree[0]) - base
        if t == C[k]:
            continue
        lo, hi = bounds(tree, 32)
        cl, cu = cb[k]
        gaps.append((lo - cu, hi - cl, N - k, t))
        if (d, h, N - k) == (3, 3, 3):
            m3.append((lo, hi, t))
    nonpositive = sum(g[0] <= 0 for g in gaps)
    lower = min(g[0] for g in gaps)
    upper = min(g[1] for g in gaps)
    scale = 10**8
    print("degree,height:", (d, h), "packed:", len(C), "other orbits:", len(gaps),
          "not strictly separated:", nonpositive,
          "minimum gap enclosure / 10^8:", (lower*scale//1, -((-upper*scale)//1)))
    if m3:
        lo, hi, t = min(m3)
        print("three vacancies: packed =", C[N-3], "closest other =", t,
              "other orbits =", len(m3),
              "closest certified unique =", all(hi < a for a, b, u in m3 if u != t))
        for j in range(33):
            cu = bounds(build(C[N-3]), j)[1]
            tl = min(bounds(build(u), j)[0] for a, b, u in m3)
            if cu < tl:
                print("simultaneous three-vacancy certificate: j =", j,
                      "packed upper =", cu, "all other lower >=", tl)
                break
```
