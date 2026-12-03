```python
from collections import Counter

N = 16
identity = (1, 0, 0, 0, 1, 0, 0, 0, 1)

def right_products(m):
    a, b, c, d, e, f, g, h, i = m
    return (
        (-a, b+a, c, -d, e+d, f, -g, h+g, i),
        (a+2*b, -b, c+b, d+2*e, -e, f+e, g+2*h, -h, i+h),
        (a, b+3*c, -c, d, e+3*f, -f, g, h+3*i, -i),
    )

mat = [identity]
index = {identity: 0}
word = [()]
step = []
for v, m in enumerate(mat):
    row = []
    for s, p in enumerate(right_products(m)):
        u = index.get(p)
        if u is None:
            if len(word[v]) == N:
                row.append(-1)
                continue
            u = index[p] = len(mat)
            mat.append(p)
            word.append(word[v] + (s,))
        row.append(u)
    step.append(row)

length = list(map(len, word))

def product(seq):
    v = 0
    for s in seq:
        v = step[v][s]
        assert v >= 0
    return v

def name(v):
    return ''.join("abc"[s] for s in word[v]) or "e"

ab = product((0, 1)*2)
bc = product((1, 2)*3)
assert ab == product((1, 0)*2) and length[ab] == 4
assert bc == product((2, 1)*3) and length[bc] == 6
assert product((0, 2)) == product((2, 0))

def interval(v):
    I = {0}
    for s in word[v]:
        I |= {step[u][s] for u in I}
    assert -1 not in I
    return I

down = []
tops = []
maximum = {}
for v, seq in enumerate(word):
    D = tuple(product(seq[:j] + seq[j+1:]) for j in range(len(seq)))
    assert len(set(D)) == length[v] and all(length[u] < length[v] for u in D)
    down.append(D)
    a, _, c = step[v]
    if min(a, c) >= 0 and max(length[a], length[c]) < length[v]:
        ac = step[a][2]
        assert ac == step[c][0] and length[ac] == length[v]-2
        tops.append(v)
        for u in (v, a, c, ac):
            assert u not in maximum
            maximum[u] = v

fields = ("tops", "eligible", "nonregular", "cosets", "zero", "zero_below_positive",
          "direct", "two_via_zero", "two_without_direct", "all_failures")
rows = [Counter() for _ in range(N+1)]
best_kind = 0
best = None
largest_I = largest_q = 0

for w in tops:
    L = length[w]
    r = rows[L]
    r["tops"] += 1
    I = interval(w)
    if ab not in I or bc not in I:
        continue
    r["eligible"] += 1
    M = {maximum[v] for v in I}
    assert M <= I and len(I) == 4*len(M)
    degree = {v: length[v] for v in I}
    projected = {v: set() for v in M}
    for v in I:
        V = maximum[v]
        for u in down[v]:
            degree[u] += 1
            U = maximum[u]
            if U != V:
                assert length[U] < length[V]
                projected[V].add(U)

    up = {v: set() for v in M}
    for v in M:
        # Independent quotient construction: delete only from the maximal lift.
        D = {maximum[u] for u in down[v]} - {v}
        assert D == projected[v]
        for u in D:
            up[u].add(v)
    for v in I:
        V = maximum[v]
        assert degree[v] == 2 + len(projected[V]) + len(up[V])
        assert degree[v] >= L

    q = {v: degree[v]-L for v in M}
    positive = {v for v in M if q[v] > 0}
    zero = M - positive
    direct = {v for v in zero if up[v] & positive}
    two = {v for v in zero if up[v] & direct}
    hits = two - direct

    # Check the conclusion over the FULL interval, including nonmaximal lifts.
    below_positive = {v for v in I if degree[v] > L}
    for v in sorted(I, key=length.__getitem__, reverse=True):
        if v in below_positive:
            below_positive.update(down[v])
    rises = zero & below_positive
    failures = rises - direct
    assert hits <= failures and bool(hits) == bool(failures)
    r.update(nonregular=int(bool(positive)), cosets=len(M), zero=len(zero),
             zero_below_positive=len(rises), direct=len(direct), two_via_zero=len(two),
             two_without_direct=len(hits), all_failures=len(failures))
    largest_I = max(largest_I, len(I))
    largest_q = max(largest_q, max(q.values()))

    kind = 3 if hits else 2 if two else 1 if direct else 0
    if kind <= best_kind:
        continue
    best_kind = kind
    if kind == 3:
        x = max(failures, key=lambda v: (length[v], -v))
        assert x in hits
    else:
        x = min(two if kind == 2 else direct)
    y = min(up[x] & direct, key=lambda v: (length[v], v)) if kind >= 2 else x
    z = min(up[y] & positive)
    assert x in interval(y) and y in interval(z)

    def point(v):
        return (name(v), length[v], degree[v], q[v])

    def neighbors(v):
        result = []
        for u in sorted(I):
            if v in down[u]:
                V = maximum[u]
                result.append((name(V), name(u), down[u].index(v)+1, degree[V], q[V]))
        assert len(result) == len(up[v])
        assert {a[0] for a in result} == {name(V) for V in up[v]}
        return result

    best = dict(kind={3:"COUNTEREXAMPLE", 2:"two-edge near miss", 1:"direct rise"}[kind],
                w=point(w), full_interval_size=len(I), quotient_size=len(M),
                x=point(x), y=point(y), z=point(z), upward_from_x=neighbors(x),
                edge_to_z=next(a for a in neighbors(y) if a[0] == name(z)))

print("Ball sizes by exact length 0..16:", [length.count(i) for i in range(N+1)])
print("length", *fields)
total = Counter()
for i, r in enumerate(rows):
    if r["tops"]:
        print(i, *(r[k] for k in fields))
    total.update(r)
print("TOTAL", *(total[k] for k in fields))
print("Largest eligible full interval:", largest_I, "largest defect:", largest_q)
print("Point format: (reduced word, length, full degree, defect).")
print("Edge format: (target coset maximum, reflected lift, 1-based letter deleted from lift to recover source, target full degree, target defect).")
print(best)
```
