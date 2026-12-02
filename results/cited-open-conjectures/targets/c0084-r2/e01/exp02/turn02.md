```python
from collections import Counter, deque
from functools import cache

def check(name, A, finite_length):
    # Columns of g are the images of the three simple roots.
    E = ((1,0,0), (0,1,0), (0,0,1))

    @cache
    def step(g, i):
        return tuple(tuple(b - A[i][j]*a for a,b in zip(g[i],g[j]))
                     for j in range(3))

    @cache
    def product(v):
        return step(product(v[:-1]), int(v[-1])) if v else E

    def descent(g, i):
        return all(c <= 0 for c in g[i])

    words, queue = {E:""}, deque([E])
    while queue:
        g = queue.popleft()
        v = words[g]
        if len(v) == 20 + finite_length:
            continue
        for i in range(3):
            h = step(g,i)
            if h not in words:
                words[h] = v + str(i)
                queue.append(h)

    @cache
    def down(g):
        # Strong exchange: delete one letter, evaluate even nonreduced products.
        v = words[g]
        D = frozenset(product(v[:i] + v[i+1:]) for i in range(len(v)))
        assert len(D) == len(v) and all(len(words[h]) < len(v) for h in D)
        return D

    xv = "12"*(finite_length//2)
    x = product(xv)

    @cache
    def above_x(g):
        return g == x or (len(words[g]) > finite_length and
                          any(above_x(h) for h in down(g)))

    stats, positive_base = Counter(), Counter()
    zero_rows = []
    for g,u in words.items():
        if len(u) > 20 or descent(g,1) or descent(g,2):
            continue
        v = u + xv
        w = product(v)
        assert len(words[w]) == len(v) and descent(w,1) and descent(w,2)
        # I_w is a union of full right fibers. Its projection is W_J-invariant
        # exactly when I_w is left W_J-stable, i.e. both nodes left-descend w.
        iw = product(v[::-1])
        if descent(iw,1) and descent(iw,2):
            stats["spherical"] += 1
            continue

        I = {E}
        for c in v:
            I |= {step(h,int(c)) for h in I}
        degree = {h:len(down(h)) for h in I}
        for h in I:
            for z in down(h):
                degree[z] += 1
        assert min(degree.values()) >= len(v) and degree[w] == len(v)
        q0 = degree[x] - len(v)
        if q0:
            stats["base positive"] += 1
            positive_base[q0] += 1
            continue

        eligible = [h for h in I if descent(h,1) and descent(h,2) and x in down(h)]
        bad = [h for h in I if degree[h] > len(v) and above_x(h)]
        category = ("regular" if not bad else "neighbor detects"
                    if any(degree[h] > len(v) for h in eligible) else "COUNTEREXAMPLE")
        stats[category] += 1
        neighbors = sorted((words[product(words[h]+xv)], degree[h]) for h in eligible)
        witness = min((words[h] for h in bad), key=lambda s:(len(s),s), default=None)
        zero_rows.append((u, len(v), len(I), neighbors,
                          max(degree.values())-len(v), witness))

    print(name, dict(stats), "positive base defect histogram", sorted(positive_base.items()))
    print("zero-base rows: (u, length(w), |I_w|, all (m_p,d_w(m_p x)), max q on I_w, witness)")
    for row in zero_rows:
        print(row)

check("C2 affine", ((2,-1,0),(-2,2,-2),(0,-1,2)), 4)
check("G2 affine", ((2,0,-1),(0,2,-3),(-1,-1,2)), 6)
```
