```python
from collections import Counter
from functools import cache
from itertools import chain, combinations, combinations_with_replacement, groupby
from math import comb, prod
import numpy as np

K = 22
z = np.arange(1, K + 1, dtype=np.int64)
kids, size, classes = [], [], {}

def forests(rem, lo, end):
    if rem == 0:
        yield ()
        return
    for a in range(lo, end):
        if size[a] > rem:
            break
        for tail in forests(rem - size[a], a, end):
            yield (a,) + tail

for s in range(1, 12):
    start = len(kids)
    for children in forests(s - 1, 0, start):
        kids.append(children)
        size.append(s)
    classes[s] = range(start, len(kids))
assert [len(r) for r in classes.values()] == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842]

@cache
def choices(s, r):
    c = classes[s]
    count = comb(len(c) + r - 1, r)
    return np.fromiter(chain.from_iterable(combinations_with_replacement(c, r)),
                       dtype=np.int16, count=count*r).reshape(count, r)

def weights(q, p):
    moments = [pow(1 - pow(q, k, p), -1, p) for k in range(1, K + 1)]
    A = [[pow(i, k, p) for i in range(1, K + 1)] + [moments[k-1]]
         for k in range(1, K + 1)]
    for j in range(K):
        h = next(h for h in range(j, K) if A[h][j])
        A[j], A[h] = A[h], A[j]
        inv = pow(A[j][j], -1, p)
        A[j] = [v*inv % p for v in A[j]]
        for h in range(K):
            if h != j:
                c = A[h][j]
                A[h] = [(a-c*b) % p for a, b in zip(A[h], A[j])]
    w = [row[-1] for row in A]
    assert all(sum(a*pow(i, k, p) for i, a in enumerate(w, 1)) % p == moments[k-1]
               for k in range(1, K + 1))
    return np.array(w, dtype=np.int64)

class Field:
    def __init__(self, q, p):
        self.q, self.p = q, p
        self.w = weights(q, p)
        self.zw = z*self.w % p
        self.F = np.empty((len(kids), K), dtype=np.int64)
        self.G = np.empty_like(self.F)
        self.S = np.empty(len(kids), dtype=np.int64)
        for a, children in enumerate(kids):
            f = z.copy()
            for b in children:
                f = f*self.G[b] % p
            self.F[a] = f
            self.S[a] = (f*self.w % p).sum() % p
            self.G[a] = (self.S[a] - f) % p
        print("field (q,p), D_22 mod p:", (q, p),
              prod(1-pow(q, k, p) for k in range(1, K+1)) % p, flush=True)

    @cache
    def small_products(self, s, r):
        if r == 1:
            return self.G[classes[s].start:classes[s].stop]
        c = choices(s, r)
        if len(c) > 4096:
            return None
        a = self.G[c[:, 0]].copy()
        for col in c[:, 1:].T:
            a = a*self.G[col] % self.p
        return a

    def dot(self, a, w):
        # Eight unreduced products fit in signed int64 at either prime.
        return sum((a[:, j:j+8] @ w[j:j+8]) % self.p
                   for j in range(0, K, 8)) % self.p

    def block(self, edge, groups, rank):
        if edge:
            a, b = choices(*groups[0])[rank].T
            same = self.dot(self.F[a]*self.F[b] % self.p, self.w)
            return (self.S[a]*self.S[b] - same) % self.p
        v = np.ones((len(rank), K), dtype=np.int64)
        for s, r in groups:
            c = choices(s, r)
            rank, j = np.divmod(rank, len(c))
            table = self.small_products(s, r)
            if table is None:
                for col in c[j].T:
                    v = v*self.G[col] % self.p
            else:
                v = v*(table[0] if len(table) == 1 else table[j]) % self.p
        return self.dot(v, self.zw)

def partitions(rem, cap):
    if rem == 0:
        yield ()
        return
    for s in range(min(rem, cap), 0, -1):
        for tail in partitions(rem-s, s):
            yield (s,) + tail

def layout(n):
    rows, start = [], 0
    for part in partitions(n-1, (n-1)//2):
        groups = tuple((s, len(list(run))) for s, run in groupby(part))
        end = start + prod(len(choices(*g)) for g in groups)
        rows.append((start, end, False, groups))
        start = end
    if n % 2 == 0:
        g = (n//2, 2)
        rows.append((start, start + len(choices(*g)), True, (g,)))
    return rows

def evaluate(field, rows, selected=None):
    out = np.empty(rows[-1][1] if selected is None else len(selected), dtype=np.int32)
    for start, end, edge, groups in rows:
        lo, hi = (start, end) if selected is None else selected.searchsorted([start, end])
        for a in range(lo, hi, 4096):
            b = min(a+4096, hi)
            ranks = np.arange(a-start, b-start) if selected is None else selected[a:b]-start
            out[a:b] = field.block(edge, groups, ranks)
    return out

def rebuild(n, rows, index):
    start, end, edge, groups = next(row for row in rows if row[0] <= index < row[1])
    rank, branches = index-start, []
    for g in groups:
        c = choices(*g)
        rank, j = divmod(rank, len(c))
        branches.extend(map(int, c[j]))
    assert rank == 0
    E = []
    next_id = 0 if edge else 1
    def attach(a, parent):
        nonlocal next_id
        root = next_id
        next_id += 1
        if parent is not None:
            E.append((parent, root))
        for b in kids[a]:
            attach(b, root)
        return root
    if edge:
        attach(branches[1], attach(branches[0], None))
    else:
        for a in branches:
            attach(a, 0)
    assert next_id == n and len(E) == n-1
    return E

def adjacency(n, E):
    adj = [[] for _ in range(n)]
    for u, v in E:
        adj[u].append(v)
        adj[v].append(u)
    return adj

def canonical(n, E):
    adj = adjacency(n, E)
    def code(v, par):
        return "(" + "".join(sorted(code(u, v) for u in adj[v] if u != par)) + ")"
    return min(code(v, -1) for v in range(n))

def numerator(n, E):
    # Independent integer calculation: count edge subsets by component sizes.
    adj = adjacency(n, E)
    def hist(v, par):
        h = {(1, ()): 1}
        for u in adj[v]:
            if u == par:
                continue
            child = hist(u, v)
            nxt = Counter()
            for (a, aa), x in h.items():
                for (b, bb), y in child.items():
                    rest = tuple(sorted(aa + bb))
                    nxt[a+b, rest] += x*y
                    nxt[a, tuple(sorted(rest + (b,)))] += x*y
            h = nxt
        return h
    parts = Counter()
    for (a, rest), count in hist(0, -1).items():
        parts[tuple(sorted(rest + (a,)))] += count
    assert sum(parts.values()) == 1 << (n-1)
    D = [1]
    for j in range(1, n+1):
        d = D + [0]*j
        for i, x in enumerate(D):
            d[i+j] -= x
        D = d
    out = [0]*(1 + n*(n-1)//2)
    for part, count in parts.items():
        f = D.copy()
        for s in part:
            for i in range(s, len(f)):
                f[i] += f[i-s]
            assert not any(f[-s:])
            del f[-s:]
        sign = (-1)**(n-len(part))
        for i, x in enumerate(f):
            out[i] += sign*count*x
    return out

f1, f2 = Field(3, 998244353), Field(7, 167772161)
for n, expected in [(20, 823065), (21, 2144505), (22, 5623756)]:
    rows = layout(n)
    assert rows[-1][1] == expected
    bic = sum(b-a for a, b, edge, _ in rows if edge)
    vals = evaluate(f1, rows)
    perm = np.argsort(vals, kind="stable")
    ordered = vals[perm]
    d = np.flatnonzero(ordered[:-1] == ordered[1:])
    ties = [perm[t[0]:t[-1]+2].tolist()
            for t in np.split(d, np.flatnonzero(np.diff(d) > 1)+1) if len(t)]
    del perm, ordered
    selected = np.array(sorted(chain.from_iterable(ties)), dtype=np.int64)
    second = dict(zip(selected.tolist(), evaluate(f2, rows, selected).tolist()))

    # Check modular evaluations against the integer numerator for both centroid
    # cases when present, including a tree from a tied bucket.
    for i in sorted({expected//3, expected-1} | ({int(selected[0])} if len(selected) else set())):
        P = numerator(n, rebuild(n, rows, i))
        for field in (f1, f2):
            q, p = field.q, field.p
            D = prod(1-pow(q, j, p) for j in range(1, n+1)) % p
            exact = sum(x*pow(q, j, p) for j, x in enumerate(P)) * pow(D, -1, p) % p
            got = vals[i] if field is f1 else evaluate(field, rows, np.array([i]))[0]
            assert exact == int(got)

    checksum, pair_count, survivors, equal = 1, 0, 0, 0
    for bucket in ties:
        for i, j in combinations(bucket, 2):
            diff = (second[i] - second[j]) % f2.p
            pair_count += 1
            checksum = checksum * diff**2 % f2.p
            if diff == 0:
                survivors += 1
                A, B = (rebuild(n, rows, k) for k in (i, j))
                ca, cb = canonical(n, A), canonical(n, B)
                assert ca != cb
                P, Q = numerator(n, A), numerator(n, B)
                print("SURVIVOR", n, "edges", A, B, "canonical codes", ca, cb, flush=True)
                if P == Q:
                    equal += 1
                    print("COUNTEREXAMPLE common D_n*S, coefficients ascending:", P, flush=True)
                else:
                    k = next(k for k in range(len(P)) if P[k] != Q[k])
                    print("exact split: degree, coefficients", k, P[k], Q[k], flush=True)
    print(dict(n=n, total=expected, unique_centroid=expected-bic, bicentroid=bic,
               same_order_pairs=comb(expected, 2),
               first_stage_nonsingleton_buckets=dict(sorted(Counter(map(len, ties)).items())),
               first_stage_tied_pairs=pair_count, second_stage_tied_pairs=survivors,
               product_squared_second_differences_mod_p2=checksum, exact_equal_pairs=equal),
          flush=True)
```
