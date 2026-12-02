```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb

P = 998244353
points = (3, 243)
p = {q: [0] + [pow((1 - pow(q, j, P)) % P, -1, P) for j in range(1, 55)]
     for q in points}

def compose(alpha, beta):
    out = []
    for a in alpha:
        run = list(beta)
        for _ in range(1, a):
            run[-1] += beta[0]
            run.extend(beta[1:])
        out.extend(run)
    return tuple(out)

def cut_inventory(w):
    counts = Counter()
    for mask in range(1 << (len(w) - 1)):
        blocks = []
        z = w[0]
        for j, v in enumerate(w[1:]):
            if mask & (1 << j):
                blocks.append(z)
                z = 0
            z += v
        counts[tuple(sorted((*blocks, z)))] += 1
    return counts

def close(b, q):
    return sum(x * y for x, y in zip(b, p[q])) % P

def branch(b, q):
    return [close(b, q)] + [-v for v in b[1:]]

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    return [v % P for v in c]

@cache
def gadget(s, path, q):
    if path:
        g = [0, 1]
        for _ in range(1, s):
            g = [0] + branch(g, q)
    else:
        g = [0] + [comb(s-1, k) * (-1)**k * pow(p[q][1], s-1-k, P) % P
                   for k in range(s)]
    return g

@cache
def marked_gadget(s, path, q):
    # Powers of z record the still-open root component, excluding its p-factor.
    g0 = [0]*s + [(-1)**(s-1)]
    g1 = [0]*(s+1)
    for u in (range(1, s) if path else (1,)):
        g1[s-u] = (-1)**(s-2) * (1 if path else s-1) * p[q][u] % P
    return g0, g1

def full(w, paths, q):
    b = gadget(w[0], w[0] in paths, q)
    for s in w[1:]:
        b = mul(gadget(s, s in paths, q), branch(b, q))
    return close(b, q)

def layers01(w, paths, q):
    b0, b1 = marked_gadget(w[0], w[0] in paths, q)
    for s in w[1:]:
        g0, g1 = marked_gadget(s, s in paths, q)
        h0, h1 = branch(b0, q), branch(b1, q)
        b0 = mul(g0, h0)
        b1 = [(x+y) % P for x, y in zip(mul(g0, h1), mul(g1, h0))]
    return close(b0, q), close(b1, q)

def tree(w, paths):
    adj = [[] for _ in range(sum(w))]
    def edge(a, b):
        adj[a].append(b)
        adj[b].append(a)
    for i in range(1, len(w)):
        edge(i-1, i)
    v = len(w)
    for r, s in enumerate(w):
        a = r
        for _ in range(1, s):
            edge(a, v)
            if s in paths:
                a = v
            v += 1
    assert v == len(adj)
    return adj

def code(adj):
    d = list(map(len, adj))
    tips = [i for i, k in enumerate(d) if k == 1]
    left = len(adj)
    while left > 2:
        left -= len(tips)
        new = []
        for u in tips:
            for v in adj[u]:
                d[v] -= 1
                if d[v] == 1:
                    new.append(v)
        tips = new
    def rooted(u, par):
        return '(' + ''.join(sorted(rooted(v, u) for v in adj[u] if v != par)) + ')'
    return min(rooted(u, -1) for u in tips)

def low_counts(adj, W):
    # Pack integer coefficients into digits wider than the total number of colorings.
    bits = 1 + len(adj)*(W+1).bit_length()
    mask = (1 << ((W+1)*bits)) - 1
    def rec(u, par):
        a = [1 << (c*bits) for c in range(W+1)]
        for v in adj[u]:
            if v != par:
                b = rec(v, u)
                total = sum(b)
                a = [(x*(total-y)) & mask for x, y in zip(a, b)]
        return a
    z = sum(rec(0, -1))
    return [(z >> (i*bits)) & ((1 << bits)-1) for i in range(W+1)]

alphas = ((1,2), (1,3), (2,3), (1,1,2))
stats, by_alpha, first_layer, ties = Counter(), Counter(), Counter(), Counter()
seen, exceptional, survivors = set(), [], []
delta = {q: 1 for q in points}
seed = ((1,2), (3,5))
for alpha in alphas:
    for m in (2, 3):
        for beta in product(range(2, 6), repeat=m):
            if not 22 <= sum(alpha)*sum(beta) <= 54:
                continue
            stats["ordered beta inputs"] += 1
            if beta > beta[::-1]:
                continue
            w, v = compose(alpha, beta), compose(alpha, beta[::-1])
            inv = cut_inventory(w)
            assert inv == cut_inventory(v)
            stats["cut-verified inputs up to beta reversal"] += 1
            stats["cut masks per side summed over those inputs"] += inv.total()
            if beta == beta[::-1]:
                assert w == v
                stats["palindromic beta (identical constructions)"] += 1
                continue
            if (alpha, beta) == seed:
                print("seed cuts (partition, multiplicity):", sorted(inv.items()), flush=True)
            sizes = sorted(set(w))
            assert sizes == sorted(set(v))
            choices = [s for s in sizes if s != 2]  # The two rooted gadgets of order 2 coincide.
            stats["literal gadget assignments up to beta reversal, nonpalindromic"] += 2**len(sizes)
            for flags in product((False, True), repeat=len(choices)):
                paths = frozenset(s for s, flag in zip(choices, flags) if flag)
                A, B = tree(w, paths), tree(v, paths)
                ca, cb = code(A), code(B)
                if ca == cb:
                    stats["isomorphic effective assignments"] += 1
                    continue
                stats["nonisomorphic effective assignments"] += 1
                by_alpha[alpha] += 1
                pair = tuple(sorted((ca, cb)))
                fresh = pair not in seen
                seen.add(pair)
                vals = [(full(w, paths, q), full(v, paths, q)) for q in points]
                for q, (x, y) in zip(points, vals):
                    if fresh:
                        delta[q] = delta[q]*(x-y)**2 % P
                        ties[q] += (x == y)
                if all(x == y for x, y in vals):
                    survivors.append((alpha, beta, sorted(paths)))
                l, r = layers01(w, paths, 3), layers01(v, paths, 3)
                assert l[0] == r[0]
                first_layer["1" if l[1] != r[1] else "unresolved at 1"] += 1
                if l[1] == r[1]:
                    exceptional.append((alpha, beta, sorted(paths)))
                if (alpha, beta) == seed:
                    a, b = low_counts(A, 20), low_counts(B, 20)
                    j = next((i for i in range(21) if a[i] != b[i]), None)
                    print("seed path sizes", sorted(paths), "full at 3,243", vals,
                          "layer 0,1 at 3", l, r, "first unequal stable coefficient",
                          None if j is None else (j, a[j], b[j]), flush=True)
print("generation:", dict(stats))
print("nonisomorphic effective assignments by alpha:", dict(by_alpha))
print("distinct unordered unrooted pairs:", len(seen))
print("full ties by point (distinct pairs):", dict(ties), "squared difference products:", delta)
print("first differing layer (effective assignments):", dict(first_layer))
print("layer exceptions:", len(exceptional), exceptional[:40])
print("full survivors:", survivors)
```
