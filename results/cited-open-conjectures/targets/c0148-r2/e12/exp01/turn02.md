```python
# Independent certificate for the first discrepancy: use (2.5) literally
# for J, proper colorings for X, and SSYT for the Schur extraction.
import numpy as np
import sympy as sp
from itertools import accumulate

rho = (3, 2, 2, 2, 1)
lam = (3, 2, 2, 1, 1, 1)
n = sum(rho)
S = sum((i+1)*r for i, r in enumerate(rho))
length = [sum(r > j for r in rho) for j in range(rho[0])]
cells = [(y, x) for y in reversed(range(len(length))) for x in range(length[y])]
idx = {c: i for i, c in enumerate(cells)}
leg = [sum(r > x for r in length[y+1:]) for y, x in cells]
attack, graph, verts, triples = [], [], [], []
for i, (y, x) in enumerate(cells):
    attack.append([j for j, (z, w) in enumerate(cells[:i])
                   if z == y or (z == y+1 and w > x)])
    graph.append([j for j, (z, w) in enumerate(cells[:i])
                  if z == y or (z == y+1 and w >= length[z]-leg[i])])
    south = idx.get((y-1, x), n)
    if south != n:
        verts.append((i, south, leg[i]+1))
    triples.extend((i, idx[y, w], south) for w in range(x+1, length[y]))
D = sum(map(len, graph))
assert (S, D) == (26, 22)

def words(content, forbidden):
    counts, word = list(content), []
    def visit(i):
        if i == n:
            yield tuple(word)
            return
        blocked = {word[j] for j in forbidden[i]}
        for c in range(len(counts)):
            if counts[c] and c not in blocked:
                counts[c] -= 1
                word.append(c)
                yield from visit(i+1)
                word.pop()
                counts[c] += 1
    yield from visit(0)

bars = (np.arange(1 << n)[:, None] >> np.arange(n)) & 1
neg = bars.sum(axis=1)
odd = (neg % 2).astype(bool)
# Check both relative orders within each same-absolute-value pair.
offsets = [order*(n+1) + np.where(bars, n-np.arange(n), np.arange(n))
           for order in (bars, 1-bars)]
u, v, w = np.array(triples).T
top, bottom, major_weight = np.array(verts).T
q = sp.symbols("q")

def hhl(content):
    result = []
    for offset in offsets:
        raw = np.zeros(2*S+n+1, dtype=np.int64)
        for word in words(content, attack):
            ranks = np.full((1 << n, n+1), 10**4, dtype=np.int64)
            ranks[:, :n] = np.array(word)*(2*n+2) + offset
            maj = (ranks[:, top] > ranks[:, bottom]) @ major_weight
            # (u,v,w) is clockwise; even rank parity is a coinversion.
            parity = ((ranks[:, u] > ranks[:, v]) ^
                      (ranks[:, u] > ranks[:, w]) ^
                      (ranks[:, v] > ranks[:, w]))
            exponent = S + maj - (~parity).sum(axis=1) - neg
            assert exponent.min() >= 0 and exponent.max() < len(raw)
            raw += (np.bincount(exponent[~odd], minlength=len(raw)) -
                    np.bincount(exponent[odd], minlength=len(raw)))
        numerator = sp.Poly.from_dict({(i,): int(a) for i, a in enumerate(raw) if a}, q)
        result.append(numerator.exquo(sp.Poly((q-1)**n, q)))
    assert result[0] == result[1]
    return result[0]

def graph_monomial(content):
    coeff = [0]*(D+1)
    for word in words(content, graph):
        desc = sum(word[j] > word[i] for i in range(n) for j in graph[i])
        coeff[D-desc] += 1
    return sp.Poly.from_dict({(i,): a for i, a in enumerate(coeff) if a}, q)

def partitions(s, cap):
    if s == 0:
        yield ()
    for k in range(min(s, cap), 0, -1):
        for tail in partitions(s-k, k):
            yield (k,) + tail

def dom(a, b):
    return all(x >= y for x, y in zip(accumulate(a+(0,)*(n-len(a))),
                                      accumulate(b+(0,)*(n-len(b)))))

def kostka(shape, content):
    boxes = [(i, j) for i, r in enumerate(shape) for j in range(r)]
    count, t = list(content), {}
    def visit(k):
        if k == n:
            return 1
        i, j = boxes[k]
        ways = 0
        for c in range(len(count)):
            if count[c] and c >= t.get((i, j-1), -1) and c > t.get((i-1, j), -1):
                t[i, j] = c
                count[c] -= 1
                ways += visit(k+1)
                count[c] += 1
                del t[i, j]
        return ways
    return visit(0)

interval = [p for p in partitions(n, n) if dom(rho, p) and dom(p, lam)]
assert interval == [rho, lam]
K = kostka(rho, lam)
print("dominance interval:", interval, "Kostka:", K, flush=True)
values = []
for extract in (hhl, graph_monomial):
    a, b = extract(rho), extract(lam)
    f = b - K*a
    print(extract.__name__, "degree-8 monomials (rho, lambda):",
          (a.nth(8), b.nth(8)), "Schur:", f.nth(8),
          "full Schur polynomial:", sp.factor(f.as_expr()), flush=True)
    values.append(f)
print("graph minus actual:", sp.factor((values[1]-values[0]).as_expr()))
```
