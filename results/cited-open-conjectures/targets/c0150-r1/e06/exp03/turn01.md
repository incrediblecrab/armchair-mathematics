```python
from collections import Counter
from functools import cache
from itertools import accumulate, product

P = 998244353
points = (3, 243)
seed = ("01001101", "01101001")

def moments(q, limit):
    L = [0] + [pow(1 - pow(q, j, P), -1, P) for j in range(1, 3*limit + 1)]
    g = L[1]
    # B_0/z = (g-z)^2; B_1/z = g^2-L[2]-gz+z^2.
    blocks = ((g*g % P, -2*g, 1), ((g*g-L[2]) % P, -g, 1))
    prev = [[1]]
    rows = [None]
    for k in range(1, limit + 1):
        curr, row = [], []
        for b in range(k + 1):
            t = int(b > 0)
            h = prev[b-t]
            poly = [0] * (len(h) + 2)
            for d, c in enumerate(blocks[t]):
                for i, x in enumerate(h):
                    poly[i+d] += c*x
            poly = [x % P for x in poly]
            curr.append(poly)
            # poly omits z^k; include the inclusion-exclusion sign here.
            val = sum(x*L[k+i] for i, x in enumerate(poly))
            row.append((val if k % 2 else -val) % P)
        prev = curr
        rows.append(row)
    assert rows[1][0] == rows[1][1]
    return rows

M = {q: moments(q, 72) for q in points}

def prefix(w):
    return [0, *accumulate(map(int, w))]

@cache
def full(w, q):
    a, f, m = prefix(w), [1], M[q]
    for j in range(1, len(a)):
        f.append(sum(f[i]*m[j-i][a[j]-a[i]] for i in range(j)) % P)
    return f[-1]

@cache
def marked(w, by_runs):
    a, f, m = prefix(w), [[1]], M[3]
    for j in range(1, len(a)):
        out = [0]*j
        for i in range(j):
            k = j-i
            shift = int(k > 1) if by_runs else k-1
            v = m[k][a[j]-a[i]]
            for d, x in enumerate(f[i]):
                out[d+shift] += x*v
        f.append([x % P for x in out])
    assert sum(f[-1]) % P == full(w, 3)
    return f[-1]

@cache
def interval_signature(w):
    a = prefix(w)
    return tuple(tuple(sorted(a[i+k]-a[i] for i in range(len(a)-k)))
                 for k in range(1, len(a)))

def firstdiff(x, y):
    return next((i for i, (a, b) in enumerate(zip(x, y)) if a != b), None)

# Independent seed certificate: count proper colorings with total weight <= D
# by conditioning on each vertex color. Pack polynomial coefficients in base R;
# fewer than R colorings exist even before requiring properness.
def stable_coefficients(w, D):
    n = 3*len(w)
    adj = [[] for _ in range(n)]
    def edge(i, j):
        adj[i].append(j)
        adj[j].append(i)
    for i, t in enumerate(w):
        r = 3*i
        edge(r, r+1)
        edge(r if t == "0" else r+1, r+2)
        if i:
            edge(r-3, r)
    bits = 1 + n*(D+1).bit_length()
    R = 1 << bits
    mask = (1 << (bits*(D+1))) - 1
    z = [1 << (bits*c) for c in range(D+1)]
    def visit(v, parent):
        f = z[:]
        for u in adj[v]:
            if u != parent:
                h = visit(u, v)
                total = sum(h) & mask
                f = [(x*(total-y)) & mask for x, y in zip(f, h)]
        return f
    total = sum(visit(0, -1)) & mask
    return [(total >> (bits*d)) & (R-1) for d in range(D+1)]

x, y = (stable_coefficients(w, 48) for w in seed)
d = firstdiff(x, y)
print("seed: first unequal stable coefficient (degree, left, right):",
      None if d is None else (d, x[d], y[d]))
print("seed: full residues (q=3,243):", [tuple(full(w,q) for q in points) for w in seed])
for by_runs in (False, True):
    x, y = (marked(w, by_runs) for w in seed)
    d = firstdiff(x, y)
    print("seed: first unequal marked degree at q=3",
          "by runs" if by_runs else "by edges", None if d is None else (d, x[d], y[d]))

def canon(w):
    return min(w, w[::-1])

def reflect(w):
    return w + w[::-1].translate(str.maketrans("01", "10"))

def interleave(s, t):
    return s + "".join(c+s for c in t)

words = ["".join(t) for k in (2,3,4) for t in product("01", repeat=k)
         if t != t[::-1]]
for label, transform in (("interleaved", lambda w: w), ("reflected interleaved", reflect)):
    pairs = set()
    for s, t in product(words, repeat=2):
        u, v = sorted(canon(transform(interleave(s, x))) for x in (t, t[::-1]))
        if u != v:
            pairs.add((u,v))
    delta, ties = [1,1], [0,0]
    edge_hist, run_hist = Counter(), Counter()
    survivors = []
    for u, v in sorted(pairs):
        diffs = [(full(u,q)-full(v,q)) % P for q in points]
        for i, h in enumerate(diffs):
            delta[i] = delta[i]*h*h % P
            ties[i] += (h == 0)
        if not any(diffs):
            survivors.append((u,v))
        edge_hist[firstdiff(marked(u, False), marked(v, False))] += 1
        run_hist[firstdiff(marked(u, True), marked(v, True))] += 1
    print(label, "pairs by tree order:", sorted(Counter(3*len(u) for u,v in pairs).items()))
    print("equal all-length interval signatures:", sum(interval_signature(u)==interval_signature(v)
                                                        for u,v in pairs), "/", len(pairs))
    print("first differing marked degree at q=3, by edges:", dict(edge_hist), "by runs:", dict(run_hist))
    print("full ties:", ties, "products of squared differences:", delta, "survivors:", survivors)

# Start each logged de Bruijn linearization at its unique all-zero k-bit window.
# Evaluate only the doubled words, including every within-order comparison.
def debruijn(k):
    tailmask = (1 << (k-1))-1
    all_edges = (1 << (1 << k))-1
    def walk(w, tail, used):
        if used == all_edges:
            assert tail == 0
            yield w
            return
        for bit in (0,1):
            e = 2*tail+bit
            if not used & (1 << e):
                yield from walk(w+str(bit), e & tailmask, used | (1 << e))
    yield from walk("0"*k, 0, 1)

for k in (4,5):
    ws = sorted({canon(reflect(u)) for u in debruijn(k)})
    vals = [tuple(full(w,q) for q in points) for w in ws]
    delta, ties, survivors = [1,1], [0,0], []
    for i, x in enumerate(vals):
        for j in range(i):
            y = vals[j]
            for h in (0,1):
                diff = x[h]-y[h]
                delta[h] = delta[h]*diff % P
                ties[h] += (diff == 0)
            if x == y:
                survivors.append((ws[j],ws[i]))
    print("reflected de Bruijn k,order,trees,pairs:", k,3*len(ws[0]),len(ws),len(ws)*(len(ws)-1)//2)
    print("full ties:", ties, "products of squared differences:", [x*x % P for x in delta],
          "survivors:", survivors)
```
