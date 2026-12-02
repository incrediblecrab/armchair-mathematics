```python
from collections import Counter

p = 998244353
Z = [0, 1]
path = [(0, 1), (0, 2)]  # middle x=0, marked endpoint y=1
core = [(3*i+a, 3*i+b) for i in range(3) for a, b in path]
core += [(1, 9), (9, 3), (4, 10), (10, 6)]  # u=9, v=10

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    return [x % p for x in c]

def explicit_pair(word):
    halves = []
    for r in (9, 10):
        edges = core.copy()
        n = 11
        for bit in word:
            s = n + int(bit)
            edges.extend([(n, n+1), (n, n+2), (r, s)])
            r, n = s, n+3
        halves.append((edges, r))
    (a, r), (b, s) = halves
    edges = a + [(i+n, j+n) for i, j in b] + [(r, s+n)]
    return [edges + [(t, 2*n)] for t in (r, s+n)]

def screen(q):
    inv = [0] + [pow(1-pow(q, j, p), -1, p) for j in range(1, 72)]

    def L(a, shift=0):
        assert a[0] == 0
        return sum(x*inv[j+shift] for j, x in enumerate(a)) % p

    def rooted(edges, r):
        adj = [[] for _ in range(len(edges)+1)]
        for a, b in edges:
            adj[a].append(b)
            adj[b].append(a)
        def visit(v, parent):
            h = Z
            for w in adj[v]:
                if w != parent:
                    k = visit(w, v)
                    h = mul(h, [L(k)] + [-x for x in k[1:]])
            return h
        return visit(r, -1)

    block = [rooted(path, r) for r in (0, 1)]
    f, g = rooted(core, 9), rooted(core, 10)
    assert L(f) == L(g) and f != g

    # F[i] is the z-polynomial multiplying y^i; each chain join
    # subtracts y times the contribution with equal endpoint colors.
    def append(F, b):
        out = []
        for i in range(len(F)+1):
            row = [-x for x in F[i-1]] if i else [0]
            if i < len(F):
                row[0] += L(F[i])
            out.append(mul(block[b], row))
        return out

    level = [("", [f], [g])]
    total = 0
    product = 1
    survivors = []
    print("q =", q)
    for m in range(1, 9):
        level = [(w+str(b), append(F, b), append(G, b))
                 for w, F, G in level for b in (0, 1)]
        if m < 3:
            continue
        hist = Counter()
        full_product = layer_m_product = 1
        for w, F, G in level:
            a = mul([L(h) for h in F], [L(h, 1) for h in G])
            b = mul([L(h) for h in G], [L(h, 1) for h in F])
            d = [(x-y) % p for x, y in zip(a, b)]
            hist[next((i for i, x in enumerate(d) if x), None)] += 1
            full = sum(d) % p
            full_product = full_product * full**2 % p
            layer_m_product = layer_m_product * d[m]**2 % p
            if not full:
                survivors.append(w)
            if q == 3:
                left, right = (L(rooted(e, 0)) for e in explicit_pair(w))
                assert full == (left-right) % p, w
                if w == "01"*(m//2) + "0"*(m%2):
                    print("sample word, left, right, difference:", w, left, right, full)
        total += len(level)
        product = product * full_product % p
        print("m, n, words, first nonzero y-degree counts, product([y^m]D)^2, product D(1)^2:",
              m, 23+6*m, len(level), dict(hist), layer_m_product, full_product)
    assert total == 504
    print("all-word squared product:", product, "zero words:", survivors)

for q in (3, 243):
    screen(q)
```
