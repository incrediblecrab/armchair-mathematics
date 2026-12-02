```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb
import networkx as nx

P = 998244353
Q = (3, 243)

# A branch is a leaf () or an unordered pair of smaller branches.
@cache
def branches(leaves):
    if leaves == 1:
        return ((),)
    out = []
    for i in range(1, leaves // 2 + 1):
        j = leaves - i
        A, B = branches(i), branches(j)
        if i == j:
            out.extend(combinations_with_replacement(A, 2))
        else:
            out.extend((a, b) for a in A for b in B)
    return tuple(out)

def forms(L):
    small = [(i, t) for i in range(1, (L-1)//2 + 1) for t in branches(i)]
    for triple in combinations_with_replacement(small, 3):
        if sum(i for i, t in triple) == L:
            yield 'V', tuple(t for i, t in triple)
    if L % 2 == 0:
        for a, b in combinations_with_replacement(branches(L//2), 2):
            yield 'E', (a, b)

def rooted(form):
    tag, t = form
    return t if tag == 'V' else (*t[0], t[1])

def code(form):
    def enc(t):
        return '(' + ''.join(map(enc, t)) + ')' if t else '.'
    return form[0] + ':' + '|'.join(map(enc, form[1]))

def parents(t):
    par = []
    def visit(t, u):
        v = len(par)
        par.append(u)
        for child in t:
            visit(child, v)
    visit(t, -1)
    return par

@cache
def inv(q, j):
    return pow(1 - pow(q, j, P), -1, P)

@cache
def hook_tables(n, q):
    edge = [0] + [pow(q, s, P)*inv(q, s) % P for s in range(1, n)]
    ratio = [0] + [pow(q, n-2*s, P)*(1-pow(q, s, P))*inv(q, n-s) % P
                   for s in range(1, n)]
    return edge, ratio

def one_source(par, q):
    n = len(par)
    edge, ratio = hook_tables(n, q)
    h = [1]*n
    terms = [inv(q, n)] + [0]*(n-1)
    for v in range(n-1, 0, -1):
        h[par[v]] += h[v]
        terms[0] = terms[0]*edge[h[v]] % P
    for v in range(1, n):
        terms[v] = terms[par[v]]*ratio[h[v]] % P
    return sum(terms) % P

@cache
def profiles(form):
    par = parents(rooted(form))
    n = len(par)
    adj = [[] for _ in par]
    for v in range(1, n):
        adj[v].append(par[v])
        adj[par[v]].append(v)
    out = Counter()
    for r in range(n):
        order = [r]
        pred = [-1]*n
        for u in order:
            for v in adj[u]:
                if v != pred[u]:
                    pred[v] = u
                    order.append(v)
        h = [1]*n
        for v in reversed(order[1:]):
            h[pred[v]] += h[v]
        out[tuple(sorted(h))] += 1
    return out

@cache
def D(n):
    a = [1]
    for j in range(1, n+1):
        a.extend([0]*j)
        for k in range(len(a)-1, j-1, -1):
            a[k] -= a[k-j]
    return tuple(a)

@cache
def hook_numerator(h):
    n = len(h)
    a = list(D(n))
    for j in h:
        for k in range(j, len(a)):
            a[k] += a[k-j]
        assert not any(a[-j:])
        del a[-j:]
    a = [0]*(sum(h)-n) + a
    assert len(a) == comb(n, 2)+1
    return tuple(a)

def exact_hook_tie(f, g):
    diff = profiles(f).copy()
    diff.subtract(profiles(g))
    diff = [(h, m) for h, m in diff.items() if m]
    if not diff:
        return True, True
    nums = [(hook_numerator(h), m) for h, m in diff]
    return all(sum(a[k]*m for a, m in nums) == 0
               for k in range(len(nums[0][0]))), False

@cache
def message(t, q):
    b = [0, 1]
    for child in t:
        a, s = message(child, q)
        factor = (s,) + tuple(-x for x in a[1:])
        c = [0]*(len(b)+len(factor)-1)
        for i, x in enumerate(b):
            if x:
                for j, y in enumerate(factor):
                    c[i+j] += x*y
        b = [x % P for x in c]
    return tuple(b), sum(b[j]*inv(q, j) for j in range(1, len(b))) % P

def tied_pairs(keys):
    buckets = defaultdict(list)
    for i, key in enumerate(keys):
        buckets[key].append(i)
    return [pair for group in buckets.values() for pair in combinations(group, 2)]

for L in (16, 17, 18):
    n = 2*L-2
    fs = list(forms(L))
    # Independently count the internal skeletons: strip all leaves, then
    # recover them uniquely by restoring the degree of every vertex to 3.
    expected = sum(max(dict(g.degree()).values()) <= 3
                   for g in nx.nonisomorphic_trees(L-2))
    assert len(fs) == expected == len(set(map(code, fs)))
    hs, ss = [], []
    for i, f in enumerate(fs):
        t = rooted(f)
        par = parents(t)
        assert len(par) == n
        hs.append(tuple(one_source(par, q) for q in Q))
        ss.append(tuple(message(t, q)[1] for q in Q))
        if i % 200 == 0:
            for j, q in enumerate(Q):
                check = 0
                for h, count in profiles(f).items():
                    term = count*pow(q, sum(h)-n, P)
                    for size in h:
                        term = term*inv(q, size) % P
                    check += term
                assert check % P == hs[-1][j]

    hp1, hp2 = tied_pairs(x for x, y in hs), tied_pairs(hs)
    sp1, sp2 = tied_pairs(x for x, y in ss), tied_pairs(ss)
    stats, samples = Counter(), {}
    delta = 1
    for i, j in hp2:
        eq, same_profiles = exact_hook_tie(fs[i], fs[j])
        kind = ('profile permutation' if same_profiles else 'arithmetic cancellation') if eq else 'modular only'
        stats[kind] += 1
        if eq:
            d = (ss[i][0]-ss[j][0]) % P
            if not d:
                d = (ss[i][1]-ss[j][1]) % P
            delta = delta*d*d % P
        if kind not in samples:
            samples[kind] = (code(fs[i]), code(fs[j]), hs[i], ss[i], ss[j])
    print("order", n, "centroid cases", dict(Counter(f[0] for f in fs)),
          "trees", len(fs), "one-source tied pairs at 3 / both", (len(hp1), len(hp2)),
          "exact classification", dict(stats), "full-S separation product on exact hook ties", delta,
          "full-S tied pairs over all trees at 3 / both", (len(sp1), len(sp2)), flush=True)
    for kind, sample in samples.items():
        print(kind, sample, flush=True)
    for i, j in sp2:
        print("FULL SURVIVOR", code(fs[i]), code(fs[j]), ss[i], flush=True)
```
