```python
import numpy as np
from bisect import bisect_right
from collections import Counter
from functools import cache
from itertools import chain, combinations, combinations_with_replacement, groupby, product
from math import comb

P = 998244353
expected = {21: 2144505, 22: 5623756}

def partitions(total, lo=1):
    if total == 0:
        yield ()
    for s in range(lo, min(10, total) + 1):
        for rest in partitions(total - s, s):
            yield (s,) + rest

def groups(part):
    return [(s, len(tuple(g))) for s, g in groupby(part)]

# A rooted type is identified by its size and its index within that size.
catalog = {}
for size in range(1, 12):
    records = []
    for part in partitions(size - 1):
        choices = [combinations_with_replacement(range(len(catalog[s])), k)
                   for s, k in groups(part)]
        for ids in product(*choices):
            records.append(tuple(zip(part, chain.from_iterable(ids))))
    catalog[size] = records
assert [len(x) for x in catalog.values()] == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842]

def branch_tables(q):
    L = [0] + [pow((1 - pow(q, j, P)) % P, -1, P) for j in range(1, 23)]
    H = {}
    for s, records in catalog.items():
        H[s] = []
        for children in records:
            a = [1]
            for t, i in children:
                b = H[t][i]
                c = [0] * (len(a) + t)
                for j, u in enumerate(a):
                    for k, v in enumerate(b):
                        c[j+k] += u*v
                a = [u % P for u in c]
            # F(z) = z*a(z); H(z) = L(F) - F(z).
            S = sum(u * L[j+1] for j, u in enumerate(a)) % P
            H[s].append([S] + [(-u) % P for u in a])
    return np.array(L, dtype=np.int64), {s: np.array(a, dtype=np.int64) for s, a in H.items()}

def mm(a, b):
    # Eight products of canonical residues fit in signed int64.
    out = np.zeros((a.shape[0], b.shape[1]), dtype=np.int64)
    for j in range(0, a.shape[1], 8):
        out += (a[:, j:j+8] @ b[j:j+8, :]) % P
    return out % P

def evaluate(n, tables):
    L, H = tables
    out = np.empty(expected[n], dtype=np.uint32)
    pos, layout = 0, []

    @cache
    def prefix(part):
        if not part:
            return np.ones((1, 1), dtype=np.int64), np.array([-1])
        s = part[-1]
        a, last = prefix(part[:-1])
        m = len(H[s])
        if len(part) >= 2 and part[-2] == s:
            row, col = np.nonzero(last[:, None] <= np.arange(m))
        else:
            row = np.repeat(np.arange(len(a)), m)
            col = np.tile(np.arange(m), len(a))
        a, b = a[row], H[s][col]
        c = np.zeros((len(row), a.shape[1] + s), dtype=np.int64)
        for j in range(s + 1):
            c[:, j:j+a.shape[1]] += (a * b[:, j:j+1]) % P
        return c % P, col

    right = {}
    for part in partitions(n - 1):
        s = part[-1]
        if s not in right:
            d = n - 1 - s
            hankel = L[1 + np.arange(d+1)[:, None] + np.arange(s+1)]
            right[s] = mm(hankel, H[s].T)
        a, last = prefix(part[:-1])
        v = mm(a, right[s])
        if len(part) >= 2 and part[-2] == s:
            v = v[last[:, None] <= np.arange(len(H[s]))]
        v = v.ravel()
        out[pos:pos+len(v)] = v
        pos += len(v)
        layout.append((pos, part))
    prefix.cache_clear()
    vertex_count = pos

    # Independent inclusion-exclusion check on the first record, the star.
    star = sum((-1)**j * comb(n-1, j) * int(L[j+1]) * pow(int(L[1]), n-1-j, P)
               for j in range(n)) % P
    assert int(out[0]) == star

    if n == 22:
        S = H[11][:, 0]
        F = (-H[11][:, 1:]) % P
        rhs = mm(L[2 + np.arange(11)[:, None] + np.arange(11)], F.T)
        for start in range(0, len(S), 96):
            ind = np.arange(start, min(start + 96, len(S)))
            v = (S[ind, None] * S[None, :] - mm(F[ind], rhs)) % P
            v = v[ind[:, None] <= np.arange(len(S))]
            out[pos:pos+len(v)] = v
            pos += len(v)
        layout.append((pos, (11, 11)))
        assert pos - vertex_count == comb(len(S) + 1, 2)
    assert pos == expected[n]
    return out, layout, vertex_count

@cache
def expand(s, i):
    return tuple(expand(t, j) for t, j in catalog[s][i])

def decode(layout, index):
    b = bisect_right([end for end, _ in layout], index)
    rank = index - (layout[b-1][0] if b else 0)
    part = layout[b][1]
    result = []
    for s, k in reversed(groups(part)):
        m = len(catalog[s])
        rank, r = divmod(rank, comb(m+k-1, k))
        lo, selected = 0, []
        for left in reversed(range(k)):
            for i in range(lo, m):
                count = comb(m-i+left-1, left)
                if r < count:
                    selected.append(expand(s, i))
                    lo = i
                    break
                r -= count
        assert r == 0 and len(selected) == k
        result = selected + result
    assert rank == 0
    return ("E" if part == (11, 11) else "V"), tuple(result)

def parens(tree):
    return "(" + "".join(map(parens, tree)) + ")"

def display(record):
    kind, branches = record
    return kind, tuple(map(parens, branches))

# Used only for pairs tied at both field evaluations.
@cache
def forests(tree):
    cur = {(1, ()): 1}
    for child in tree:
        nxt = Counter()
        for (a, A), u in cur.items():
            for (b, B), v in forests(child).items():
                nxt[a, tuple(sorted(A+B+(b,)))] += u*v   # edge omitted
                nxt[a+b, tuple(sorted(A+B))] -= u*v     # edge retained
        cur = nxt
    return cur

def numerator(record, n):
    kind, branches = record
    tree = branches if kind == "V" else branches[0] + (branches[1],)
    weights = Counter()
    for (a, A), u in forests(tree).items():
        weights[tuple(sorted(A+(a,)))] += u
    K = n*(n-1)//2
    D = [1] + [0]*K
    for j in range(1, n+1):
        for i in range(K, j-1, -1):
            D[i] -= D[i-j]
    ans = [0]*(K+1)
    for sizes, u in weights.items():
        v = D.copy()
        for j in sizes:
            for i in range(j, K+1):
                v[i] += v[i-j]
        for i, x in enumerate(v):
            ans[i] += u*x
    return ans

tables = {q: branch_tables(q) for q in (3, 9)}
for n in (21, 22):
    x, layout, split = evaluate(n, tables[3])
    y, layout9, split9 = evaluate(n, tables[9])
    assert layout == layout9 and split == split9
    order = np.argsort(x)
    sorted_x = x[order]
    links = np.flatnonzero(sorted_x[1:] == sorted_x[:-1])
    buckets = {}
    for k in links:
        residue = int(sorted_x[k])
        if residue not in buckets:
            buckets[residue] = [int(order[k])]
        buckets[residue].append(int(order[k+1]))
    ties = Counter()
    survivors = []
    sample = None
    for residue, ids in buckets.items():
        for i, j in combinations(ids, 2):
            edge_count = int(i >= split) + int(j >= split)
            ties[edge_count] += 1
            if y[i] == y[j]:
                survivors.append((i, j))
            elif sample is None or (edge_count == 1 and sample[0] != 1):
                sample = edge_count, residue, i, j
    print("order", n, "vertex-centroid", split, "edge-centroid", len(x)-split,
          "total", len(x), "unordered comparisons", comb(len(x), 2))
    print("distinct q=3", len(x)-len(links), "distinct q=9", len(np.unique(y)),
          "q=3 tied unordered pairs (VV,VE,EE)", tuple(ties[k] for k in range(3)),
          "pairs tied at both", len(survivors))
    if sample:
        _, residue, i, j = sample
        print("example q=3 tie", residue,
              [(display(decode(layout, h)), int(y[h])) for h in (i, j)])
    for i, j in survivors:
        a, b = decode(layout, i), decode(layout, j)
        A, B = numerator(a, n), numerator(b, n)
        k = next((k for k in range(len(A)) if A[k] != B[k]), None)
        print("double tie", display(a), display(b), "residues", int(x[i]), int(y[i]))
        if k is None:
            print("COUNTEREXAMPLE: common D_n*S, coefficients ascending:", A)
        else:
            print("first differing numerator coefficient:", k, A[k], B[k])
    print(flush=True)
```
