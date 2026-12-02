```python
from collections import Counter, defaultdict

def word(s):
    return tuple(map(int, s))

def show(a):
    return ''.join(map(str, a))

J = (0, 1, 3, 4, 5)
R = word("01345")
X = word("32452132052") + R
Z = word("3242352132052") + R
W0 = word("252342152342152342152032")
W = W0 + R
rho = (1,) * 6
omega = (0, 0, 1, 0, 0, 0)
adj = tuple(J if i == 2 else (2,) for i in range(6))
Yroot = "011101"

# Dynkin labels of a weight; rho has trivial stabilizer, omega has stabilizer W_J.
def s(i, p):
    a, b, c, d, e, f = p
    if i == 0: return (-a, b, c+a, d, e, f)
    if i == 1: return (a, -b, c+b, d, e, f)
    if i == 2: return (a+c, b+c, -c, d+c, e+c, f+c)
    if i == 3: return (a, b, c+d, -d, e, f)
    if i == 4: return (a, b, c+e, d, -e, f)
    return (a, b, c+f, d, e, -f)

def act(a, p=rho):
    for i in reversed(a):
        p = s(i, p)
    return p

def reduced(p):
    a = []
    while p != rho:
        i = next(i for i in range(6) if p[i] < 0)
        a.append(i)
        p = s(i, p)
    return tuple(a)

def below(p, upper):
    # Greedy subword test on regular weights, stripping left descents.
    for i in upper:
        if p[i] < 0:
            p = s(i, p)
    return p == rho

def maximal(a):
    inv = act(a[::-1])
    return all(inv[j] < 0 for j in J)

x, z = act(X), act(Z)
for a in (X, Z, W):
    assert len(reduced(act(a))) == len(a) and maximal(a)
assert below(x, Z) and below(z, W)

# Every coset below the top occurs by acting on omega by a subword.
# Keep a shortest such word for each coset.
reps = {omega: ()}
for i in reversed(W0):
    old = reps
    reps = old.copy()
    for p, a in old.items():
        q = s(i, p)
        if q not in reps or len(a) + 1 < len(reps[q]):
            reps[q] = (i,) + a

tops = []
for a in reps.values():
    u = a + R
    if below(z, u):
        assert len(reduced(act(u))) == len(u) and maximal(u) and below(act(u), W)
        tops.append(u)
tops.sort(key=lambda u: (u == W, -len(u), u))

# A downward reflection at an upper endpoint deletes one position of
# a reduced subword. Its left root is the preceding subword on alpha_i.
def on_root(i, b):
    return b[:i] + (sum(b[j] for j in adj[i]) - b[i],) + b[i+1:]

roots = set()
for k, i in enumerate(W):
    B = {tuple(int(j == i) for j in range(6))}
    for j in reversed(W[:k]):
        B |= {on_root(j, b) for b in B}
    roots.update(b if sum(b) > 0 else tuple(-v for v in b) for b in B)

labels = [(b, tuple(2*b[i] - sum(b[j] for j in adj[i]) for i in range(6)))
          for b in sorted(roots)]

def neighbors_at_w(p):
    out = []
    for b, Ab in labels:
        pairing = sum(v*c for v, c in zip(p, b))
        assert pairing != 0
        q = tuple(v - pairing*c for v, c in zip(p, Ab))
        if below(q, W):
            out.append((b, q, pairing > 0))
    assert len(out) == len({q for _, q, _ in out})
    return out

Nx = neighbors_at_w(x)
vs = {show(b): q for b, q, up in Nx if up and maximal(reduced(q))}
vs = dict(sorted(vs.items(), key=lambda item: (len(reduced(item[1])), item[0])))
vertices = {"x": x, "z": z, **vs}
N = {k: [q for _, q, _ in (Nx if k == "x" else neighbors_at_w(p))]
     for k, p in vertices.items()}
print("root labels:", len(roots), "cosets below w:", len(reps),
      "maximal tops in [z,w]:", len(tops))
print("baseline (vertex, length, unrestricted degree):",
      [(k, len(reduced(p)), len(N[k])) for k, p in vertices.items()])
assert len(N["x"]) == 29 and len(N["z"]) == 30
assert len(vs) == 8 and {k for k in vs if len(N[k]) > 29} == {Yroot}

def degree(k, u):
    return sum(below(q, u) for q in N[k])

# Independent recount for hits: descend through [x,u] by covers in W,
# not in the quotient. Each reduced-word deletion gives one downward
# reflection; count incidences to our vertices, adding their own inversions.
def independent(u, expected):
    by_point = {vertices[k]: k for k in expected}
    counts = {k: len(reduced(vertices[k])) for k in expected}
    max_up = set()
    level = {act(u): u}
    while level:
        nxt = {}
        for p, a in level.items():
            if len(a) <= len(X):
                continue
            for j in range(len(a)):
                deletion = a[:j] + a[j+1:]
                q = act(deletion)
                if q in by_point:
                    counts[by_point[q]] += 1
                if q == x and maximal(a):
                    max_up.add(p)
                if q not in nxt and len(reduced(q)) == len(deletion) and below(x, deletion):
                    nxt[q] = deletion
        level = nxt
    assert max_up == {vertices[k] for k in expected if k in vs}
    assert counts == expected
    return counts

fields = ("total", "y_out", "x0", "x0_zpos", "eligible_y_out",
          "y_in_neutral", "eligible_y_in_neutral", "eligible_y_in_positive", "hits")
stats = defaultdict(Counter)
examples = {}
hits = []
for u in tops:
    m = len(u)
    h = len(W) - m
    C = stats[h]
    C["total"] += 1
    yin = below(vs[Yroot], u)
    C["y_out"] += not yin
    dy = degree(Yroot, u) if yin else None
    if yin:
        assert (dy == m) == (len(N[Yroot]) - dy == h + 1)
        C["y_in_neutral"] += dy == m
    dx = degree("x", u)
    if len(N["x"]) - dx != h:
        continue
    C["x0"] += 1
    dz = degree("z", u)
    if len(N["z"]) - dz > h:
        continue
    assert dx == m < dz
    C["x0_zpos"] += 1
    case = "eligible_y_out" if not yin else (
        "eligible_y_in_neutral" if dy == m else "eligible_y_in_positive")
    C[case] += 1
    D = {"x": dx, "z": dz}
    for k, p in vs.items():
        if below(p, u):
            D[k] = dy if k == Yroot else degree(k, u)
            if k != Yroot:
                assert (D[k] == m) == (len(N[k]) - D[k] == h)
    positive = tuple(k for k in vs if k in D and D[k] > m)
    examples.setdefault(case, (show(u), h, D, positive))
    if not positive:
        C["hits"] += 1
        hits.append((show(u), h, independent(u, D)))

print("h", *fields)
for h, C in sorted(stats.items()):
    print(h, *(C[f] for f in fields))
print("TOTAL", *(sum(C[f] for C in stats.values()) for f in fields))
for case, example in examples.items():
    print("EXAMPLE", case, example)
print("INDEPENDENTLY RECOUNTED HITS:", hits)
```
