```python
from collections import Counter, deque
from fractions import Fraction
import sympy as sp

S = 10000
x = sp.Symbol("x")

def complete(n, d):
    p = [-1]
    children = [[] for _ in range(n)]
    for v in range(n):
        k = min(n - len(p), d if v == 0 else d - 1)
        children[v] = list(range(len(p), len(p) + k))
        p.extend([v] * k)
        if len(p) == n:
            break

    # A rooted orbit is specified by the parent's orbit and the child's subtree type.
    types, shape = {}, [0] * n
    for v in reversed(range(n)):
        key = tuple(sorted(shape[w] for w in children[v]))
        shape[v] = types.setdefault(key, len(types))
    ids, orbit = {}, [0] * n
    for v in range(n):
        key = (-1 if v == 0 else orbit[p[v]], shape[v])
        orbit[v] = ids.setdefault(key, len(ids))
    return p, orbit

def two_hubs(d, t, h):
    p, orbit, layer = [-1, 0], [0, 0], [0, 1]
    for level in range(1, h + 1):
        start = len(p)
        for v in layer:
            p.extend([v] * (t if level == 1 else d - 1))
        layer = range(start, len(p))
        orbit.extend([level] * len(layer))
    return p, orbit

def quotient(p, orbit, n, d):
    assert len(p) == len(orbit) == n
    adj = [[] for _ in p]
    for v in range(1, n):
        w = p[v]
        assert 0 <= w < v
        adj[w].append(v)
        adj[v].append(w)
    assert max(map(len, adj)) == d

    sizes = Counter(orbit)
    reps = {c: v for v, c in enumerate(orbit)}
    Q = []
    for c in range(len(sizes)):
        row = [0] * len(sizes)
        todo = deque([(reps[c], -1, 0)])
        while todo:
            v, parent, dist = todo.popleft()
            row[orbit[v]] += dist
            for w in adj[v]:
                if w != parent:
                    todo.append((w, v, dist + 1))
        Q.append(row)
    assert all(sizes[i]*Q[i][j] == sizes[j]*Q[j][i]
               for i in sizes for j in sizes)
    return Q

def primitive_sturm(P):
    # Positive rescalings of the ordinary signed Euclidean remainders.
    seq = [P, P.diff().primitive()[1]]
    while seq[-1].degree() > 0:
        a, b = seq[-2:]
        r = a.prem(b)
        if r.is_zero:
            break
        exponent = a.degree() - b.degree() + 1
        if b.LC() > 0 or exponent % 2 == 0:
            r = -r
        seq.append(r.primitive()[1])
    return [list(map(int, f.all_coeffs())) for f in seq]

def horner(coeffs, k):
    v = 0
    for a in coeffs:
        v = v*k + a
    return v

def variations(values):
    signs = [v > 0 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def isolate(Q):
    P = sp.Poly.from_list(sp.Matrix(Q).charpoly().all_coeffs(), x, domain=sp.ZZ)
    seq = primitive_sturm(P)
    scaled = [[a*S**i for i, a in enumerate(f)] for f in seq]
    def V(k):
        return variations(horner(f, k) for f in scaled)
    vinf = variations(f[0] for f in seq)
    assert V(0) == vinf + 1  # exactly one distinct positive root

    lo, hi = 0, (max(map(sum, Q)) + 1)*S
    f = scaled[0]
    assert horner(f, lo) < 0 < horner(f, hi)
    while hi - lo > 1:
        mid = (lo + hi)//2
        y = horner(f, mid)
        if y == 0:
            return (mid, mid), seq[0]
        if y < 0:
            lo = mid
        else:
            hi = mid
    assert V(lo) == vinf + 1 and V(hi) == vinf
    return (lo, hi), seq[0]

results = []
for d in range(4, 17):
    for t in range((d + 1)//2, d - 1):
        for h in (2, 3):
            n = 2 + 2*t*sum((d - 1)**j for j in range(h))
            C = quotient(*complete(n, d), n, d)
            H = quotient(*two_hubs(d, t, h), n, d)
            assert len(H) == h + 1
            (cl, cu), pc = isolate(C)
            (hl, hu), ph = isolate(H)
            order = "H>C" if hl > cu else "H<C" if hu < cl else "overlap"
            results.append(dict(key=(d,t,h), n=n, C=(cl,cu), H=(hl,hu),
                                order=order, pc=pc, ph=ph,
                                gap=(Fraction(hl-cu,S), Fraction(hu-cl,S)),
                                rel=(Fraction(hl-cu,cu), Fraction(hu-cl,cl))))
print("Sturm intervals: endpoints below are integers divided by", S)
for h in (2, 3):
    R = [r for r in results if r["key"][2] == h]
    print("height", h, "order counts", dict(Counter(r["order"] for r in R)))
    print("delta: (t, complete lower endpoint, two-hub lower endpoint); upper = lower + 1 unless exact")
    for d in range(4, 17):
        print(d, [(r["key"][1],r["C"][0],r["H"][0]) for r in R if r["key"][0] == d])
    for metric in ("gap", "rel"):
        decreasing = []
        for d in range(4, 17):
            group = [r for r in R if r["key"][0] == d]
            if len(group) > 1 and all(a[metric][0] > b[metric][1]
                                     for a,b in zip(group,group[1:])):
                decreasing.append(d)
        print(metric, "certifiably decreases at every t-step for deltas", decreasing)

focus = {(8,4,2)}
for metric in ("gap", "rel"):
    ranked = sorted(results, key=lambda r: r[metric][0])
    r = ranked[0]
    focus.add(r["key"])
    print("minimum", metric, r["key"], str(r[metric][0]), str(r[metric][1]),
          "uniquely ranked:", r[metric][1] < ranked[1][metric][0])

for r in results:
    if r["key"] not in focus and r["order"] == "H>C" and all(a<b for a,b in (r["C"],r["H"])):
        continue
    print("detail", r["key"], "n", r["n"], "C", r["C"], "H", r["H"], r["order"])
    if r["order"] == "overlap":
        print("characteristic coefficients C,H:", r["pc"], r["ph"])
        continue
    A, B = sorted((r["C"],r["H"]))
    q = Fraction(A[1]//S + 1)
    if q*S >= B[0]:
        q = Fraction(A[1]+B[0], 2*S)
    assert A[1] < q*S < B[0]
    print("separator", q, "det(qI-Q_C)", horner(r["pc"], q),
          "det(qI-Q_H)", horner(r["ph"], q))
```
