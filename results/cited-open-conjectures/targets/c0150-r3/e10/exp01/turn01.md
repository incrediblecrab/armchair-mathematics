```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, prod

# Type 0 is a padding leaf. Every other type has an unordered triple of children.
children = [()]
order = [1]
layers = [[0]]
lookup = {}
for m in range(1, 15):
    first = len(children)
    for a in range((m - 1) // 3 + 1):
        for b in range(a, (m - 1 - a) // 2 + 1):
            c = m - 1 - a - b
            for i in layers[a]:
                for j in layers[b]:
                    if i > j:
                        continue
                    for k in layers[c]:
                        if j <= k:
                            t = (i, j, k)
                            lookup[t] = len(children)
                            children.append(t)
                            order.append(3*m + 1)
    layers.append(range(first, len(children)))
    counts = [len(g) for g in layers[:-1]]
    # Independent cycle-index count of unordered triples.
    fixed_id = sum(counts[i]*counts[j]*counts[m-1-i-j]
                   for i in range(m) for j in range(m-i))
    fixed_swap = sum(counts[m-1-2*i]*counts[i] for i in range((m-1)//2+1))
    fixed_cycle = counts[(m-1)//3] if (m-1) % 3 == 0 else 0
    assert 6*len(layers[m]) == fixed_id + 3*fixed_swap + 2*fixed_cycle

def node(*ids):
    return lookup[tuple(sorted(ids + (0,)*(3-len(ids))))]

one = node()
chain = node(one)
path, fork = node(chain), node(one, one)
control = (node(node(path, chain), node(fork, one, one)),
           node(node(fork, chain), node(path, one, one)))
assert control[0] != control[1] and all(order[i] == 40 for i in control)

# Encode a histogram as a base-64 integer; its entries are at most 43.
unit = [1 << (6*s) for s in range(44)]
home = [unit[1]]
for i, t in enumerate(children[1:], 1):
    home.append(unit[order[i]] + sum(home[j] for j in t))

def all_hist(i):
    n = order[i]
    out = []
    stack = [(i, home[i])]
    while stack:
        v, h = stack.pop()
        out.append(h)
        for w in children[v]:
            s = order[w]
            stack.append((w, h - unit[s] + unit[n-s]))
    assert len(out) == n
    return sorted(out)

def adjacency(i):
    g = []
    def visit(t):
        v = len(g)
        g.append([])
        for j in children[t]:
            w = visit(j)
            g[v].append(w)
            g[w].append(v)
        return v
    visit(i)
    return g

def direct_hist(i):
    g = adjacency(i)
    hs = []
    for r in range(len(g)):
        sizes = []
        def visit(v, parent):
            s = 1 + sum(visit(w, v) for w in g[v] if w != parent)
            sizes.append(s)
            return s
        visit(r, -1)
        hs.append(sum(unit[s] for s in sizes))
    return sorted(hs)

hc = all_hist(control[0])
assert hc == all_hist(control[1]) == direct_hist(control[0]) == direct_hist(control[1])
print("control histogram: distinct rooted histograms, multiplicities, minimum one-source weight:",
      len(set(hc)), sorted(Counter(hc).values()),
      min(sum(s*((h >> (6*s)) & 63) for s in range(1, 40)) for h in hc))

def evaluate(q, p):
    den = [(1-pow(q, j, p)) % p for j in range(1, 44)]
    inv = [pow(d, -1, p) for d in den]
    values = [inv[0]]
    factors = [[inv[0], p-1]]
    for i, t in enumerate(children[1:], 1):
        # f stores F_i(z)/z; factors[j] stores S_j - F_j(z).
        f = [1]
        for j in t:
            v = factors[j]
            h = [0]*(len(f)+len(v)-1)
            for k, x in enumerate(f):
                for l, y in enumerate(v):
                    h[k+l] += x*y
            f = h
        assert len(f) == order[i]
        s = sum(x*y for x, y in zip(f, inv)) % p
        values.append(s)
        if order[i] < 43:
            factors.append([s] + [(-x) % p for x in f])
    print("q,p,D40,D43:", q, p, prod(den[:40]) % p, prod(den) % p)
    return values

pa, pb = 998244353, 167772161
A, B = evaluate(3, pa), evaluate(7, pb)
print("control (a,b) in unswapped, swapped order:", [(A[i], B[i]) for i in control])

# Independently count actual proper colorings through weight K, with exact integer
# coefficients packed into radix 2**bits. The unrestricted count bounds each digit.
K = 48
bits = comb(K+43, 43).bit_length()
mask = (1 << ((K+1)*bits)) - 1
digit = (1 << bits) - 1

@cache
def by_color(i):
    branches = [by_color(j) for j in children[i]]
    f = tuple((prod(total - fixed[c] for total, fixed in branches) << (bits*c)) & mask
              for c in range(K+1))
    return sum(f), f

def first_split(i, j):
    x, y = by_color(i)[0], by_color(j)[0]
    for k in range(K+1):
        u, v = (x >> (bits*k)) & digit, (y >> (bits*k)) & digit
        if u != v:
            return k, u, v
    return None, None, None

print("control first differing weight and integer coefficients:", first_split(*control))
print("rows: n, trees, nonsingleton histogram buckets {size:count}, within-bucket pairs,"
      " ties at a, ties at b, squared-difference products at a,b, first-split weights,"
      " all-family ties at a, all-family ties at both")
survivors = []
for m in range(8, 15):
    n = 3*m+1
    buckets = defaultdict(list)
    global_a = defaultdict(list)
    width = (6*(n+1)+7)//8
    for i in layers[m]:
        key = b"".join(h.to_bytes(width, "little") for h in all_hist(i))
        buckets[key].append(i)
        global_a[A[i]].append(i)
    freq = Counter()
    split_weights = Counter()
    pairs = ta = tb = 0
    da = db = 1
    for group in buckets.values():
        if len(group) < 2:
            continue
        freq[len(group)] += 1
        for i, j in combinations(group, 2):
            pairs += 1
            da = da*(A[i]-A[j])**2 % pa
            db = db*(B[i]-B[j])**2 % pb
            ta += A[i] == A[j]
            tb += B[i] == B[j]
            split_weights[first_split(i, j)[0]] += 1
    ga = gab = 0
    for group in global_a.values():
        for i, j in combinations(group, 2):
            ga += 1
            if B[i] == B[j]:
                gab += 1
                survivors.append((i, j))
    print(n, len(layers[m]), dict(freq), pairs, ta, tb, da, db,
          dict(split_weights), ga, gab, flush=True)

def unrooted_code(g):
    def code(v, par):
        return "(" + "".join(sorted(code(w, v) for w in g[v] if w != par)) + ")"
    return min(code(r, -1) for r in range(len(g)))

for i, j in survivors:
    for t in (i, j):
        g = adjacency(t)
        print("modular survivor:", t, unrooted_code(g),
              [(v, w) for v in range(len(g)) for w in g[v] if v < w])
print("total double-evaluation survivors:", len(survivors))
```
