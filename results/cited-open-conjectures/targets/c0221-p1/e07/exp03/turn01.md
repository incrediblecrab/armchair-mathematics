```python
from itertools import product
from functools import lru_cache
from math import gcd, lcm, prod
from collections import Counter

def triples(d):
    return product(*(range(x + 1) for x in d))

def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))

@lru_cache(None)
def F(T, q):
    return prod(1 + h*q for v in T for h in range(1, sum(v), 2))

def build(d):
    odd = [v for v in triples(d) if sum(v) in (1, 3, 5, 7)]
    def targets(rem, prefix, lo):
        if len(prefix) == 4:
            if sum(rem) in (1, 3, 5, 7):
                yield prefix + (rem,)
            return
        for i in range(lo, len(odd)):
            v = odd[i]
            w = sub(rem, v)
            if min(w) >= 0 and sum(w) >= 4 - len(prefix):
                yield from targets(w, prefix + (v,), i)

    T = sorted(targets(d, (), 0))
    raw = []
    keys = set()
    for t in T:
        row = {}
        # Coefficient of this particular target representative in a hit
        # on a sum of DISTINCT source monomials: count backwards.
        for j, v in enumerate(t):
            for a in triples(v):
                if sum(a) not in (2, 4, 6):
                    continue
                s = list(t)
                s[j] = sub(v, a)
                key = (a, tuple(sorted(s[:4])) + (s[4],))
                c, w = row.get(key, (0, 0))
                row[key] = (c + 1, w + sum(s[j]))
        raw.append(row)
        keys.update(row)

    keys = sorted(keys)
    ix = {key: i for i, key in enumerate(keys)}
    n = len(keys)
    heavy = [i for i, t in enumerate(T) if max(map(sum, t)) == 7]
    hix = {i: k for k, i in enumerate(heavy)}
    h = len(heavy)
    top = []
    bottom = [{n+h: 1} for _ in heavy]
    for i, (t, row) in enumerate(zip(T, raw)):
        r = {}
        for (a, s), (c, w) in row.items():
            k = sum(a)
            j = ix[a, s]
            r[j] = c
            b = c if k == 4 and i in hix else 0
            if b:
                bottom[hix[i]][j] = b
            # Gauge the original c+qw into c+ub, u=-2q/(1+5q).
            # Both sides have degree <=4; five integer checks certify identity.
            for q in range(5):
                g = prod(1 + z*q for z in range(3, k, 2))
                assert ((1+5*q)*g*F(s,q)*(c+q*w)
                        == F(t,q)*((1+5*q)*c-2*q*b))
        if i in hix:
            r[n+hix[i]] = 1
        top.append(r)
    print("degree", d, "target orbits", len(T), "hits by order",
          dict(sorted(Counter(sum(a) for a, s in keys).items())),
          "size-seven target orbits", h, flush=True)
    return top + bottom, len(T), n, h

def primitive(x):
    g = gcd(*x.values()) if x else 1
    return {k: v//g for k, v in x.items()} if g > 1 else x

def cancel(x, y, j, p):
    if p:
        a, b = 1, x[j]*pow(y[j], -1, p) % p
    else:
        g = gcd(x[j], y[j])
        a, b = y[j]//g, x[j]//g
    out = x.copy() if a == 1 else {k: a*v for k, v in x.items()}
    for k, v in y.items():
        w = out.get(k, 0) - b*v
        if p:
            w %= p
        if w:
            out[k] = w
        else:
            out.pop(k, None)
    return out if p else primitive(out)

def insert(x, basis, p):
    while x:
        j = min(x)
        if j not in basis:
            basis[j] = x
            return x
        x = cancel(x, basis[j], j, p)
    return {}

def times(x, rows, p):
    out = {}
    for i, a in x.items():
        for j, b in rows[i].items():
            out[j] = out.get(j, 0) + a*b
    if p:
        return {k: v % p for k, v in out.items() if v % p}
    return primitive({k: v for k, v in out.items() if v})

def test(data, p):
    rows, m, n, h = data
    rows = [r.copy() for r in rows]
    adj = [set() for _ in range(n)]
    for i, r in enumerate(rows):
        for j in r:
            if j < n:
                adj[j].add(i)
    active = set(range(m))
    rank = 0

    # Eliminate only in A of [A U; V 0], where the gauged pencil is
    # A+uUV. Bottom rows carry an extra coordinate tracking row scaling.
    while True:
        best = None
        for i in active:
            row = rows[i]
            a = len(row) - 1
            for j, v in row.items():
                if j < n:
                    b = len(adj[j]) - 1
                    score = (a*b, a+b, abs(v).bit_length(), i, j)
                    if best is None or score < best:
                        best = score
        if best is None:
            break
        i, j = best[-2:]
        active.remove(i)
        pivot = rows[i]
        for k in pivot:
            if k < n:
                adj[k].remove(i)
        for ii in tuple(adj[j]):
            old = rows[ii]
            new = cancel(old, pivot, j, p)
            for k in old.keys() - new.keys():
                if k < n:
                    adj[k].remove(ii)
            for k in new.keys() - old.keys():
                if k < n:
                    adj[k].add(ii)
            rows[ii] = new
        rank += 1

    C = [{k-n: v for k, v in rows[i].items()} for i in sorted(active)]
    scales = [r[n+h] for r in rows[m:]]
    L = 1 if p else lcm(*map(abs, scales))
    D, E = [], []
    for r, s in zip(rows[m:], scales):
        f = pow(s, -1, p) if p else L//s
        def scale(v):
            return f*v % p if p else f*v
        D.append({k: scale(v) for k, v in r.items() if k < n})
        E.append({k-n: scale(v) for k, v in r.items() if n <= k < n+h})

    # Schur complement: u*C*(I-uE)^(-1)*D before harmless common
    # denominator clearing. Test CD, CED, ... until the row span closes.
    span = {}
    front = [v for c in C if (v := insert(c, span, p))]
    layers = []
    while front:
        image = {}
        for v in front:
            insert(times(v, D, p), image, p)
        layers.append((len(front), len(image)))
        if image:
            break
        front = [w for v in front if (w := insert(times(v, E, p), span, p))]
    print("field", f"F_{p}" if p else "Q",
          "rank M0", rank, "ker", n-rank, "coker", m-rank,
          "(new Krylov rows, obstruction rank) by order", layers,
          "first nonzero order" if front else "all orders vanish",
          len(layers) if front else "", flush=True)

blocks = [build(d) for d in ((4,4,3), (5,3,3))]
for p in (1009, 0):
    for d, block in zip(((4,4,3), (5,3,3)), blocks):
        print("testing", d, flush=True)
        test(block, p)
```
