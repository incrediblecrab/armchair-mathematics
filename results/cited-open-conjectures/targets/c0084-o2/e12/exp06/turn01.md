```python
from collections import Counter, defaultdict
import numpy as np

# Coordinates of w^{-1} rho in simple-coroot pairings; rho starts strictly dominant.
# A positive coordinate means right multiplication by that generator raises length.
S = range(4)
alphabet = "012d"
E = (1, 1, 1, 1)
def step(p, s):
    a, b, c, d = p
    if s == 0: return (-a, b, c+a, d+a)
    if s == 1: return (a, -b, c+b, d)
    if s == 2: return (a+c, b+3*c, -c, d+2*c)
    return (a+d, b, c+2*d, -d)

def point(word):
    p = E
    for s in word:
        p = step(p, s)
    return p

def text(word):
    return "".join(alphabet[s] for s in word)

v = tuple(map(int, "21201201201212"))
a = tuple(map(int, "01201"))
z = tuple(map(int, "01201212"))

# Minimal representatives for H\W have no left descent in 0,1,2.
# Every prefix of a reduced word for such a representative is also minimal.
children = defaultdict(list)
front = {E: ()}
ntails = [1]
for k in range(1, 11):
    nxt = {}
    for p, u in front.items():
        for s in S:
            if p[s] < 0:
                continue
            t = step(p, s)
            if t in nxt:
                continue
            us = u + (s,)
            inv = point(reversed(us))
            if min(inv[:3]) > 0:
                nxt[t] = us
                children[u].append(s)
    ntails.append(len(nxt))
    front = nxt
print("Minimal tails by length 1..10:", ntails[1:], flush=True)

# Intern the union of the required lower intervals using the subword property.
points = [E]
index = {E: 0}
length = [0]
edges = [[-1] for s in S]
def right(i, s):
    row = edges[s]
    j = row[i]
    if j >= 0:
        return j
    p = points[i]
    t = step(p, s)
    j = index.get(t)
    if j is None:
        j = index[t] = len(points)
        points.append(t)
        length.append(length[i] + (1 if p[s] > 0 else -1))
        for r in edges:
            r.append(-1)
    row[i] = j
    row[j] = i
    return j

base = {0}
for s in v:
    base |= {right(i, s) for i in base}

def build(u, I):
    for s in children[u]:
        build(u+(s,), I | {right(i, s) for i in I})
build((), base)

N = len(points)
for i, p in enumerate(points):
    for s in S:
        if p[s] < 0 and edges[s][i] < 0:
            j = index[step(p, s)]  # the union is a lower ideal
            edges[s][i], edges[s][j] = j, i
go = np.asarray(edges, dtype=np.int32)
ell = np.asarray(length, dtype=np.int32)
des = np.array([next((s for s in S if p[s] < 0), -1) for p in points],
               dtype=np.int8)
Lmax = int(ell.max())
assert Lmax == len(v) + 10
print("Vertices in union:", N, "maximum length:", Lmax, flush=True)

# All downward reflection neighbors, not just covers. For y=p*s reduced,
# deleting each letter yields p and the elements b*s for b in down(p).
down = np.full((N, Lmax), N, dtype=np.int32)
for l in range(1, Lmax+1):
    for s in S:
        ys = np.flatnonzero((ell == l) & (des == s))
        ps = go[s, ys]
        assert np.all(ps >= 0) and np.all(ell[ps] == l-1)
        if l > 1:
            ds = go[s, down[ps, :l-1]]
            assert np.all(ds >= 0) and np.all(ell[ds] < l)
            down[ys, :l-1] = ds
        down[ys, l-1] = ps

def spelling(i):
    out = []
    while i:
        s = int(des[i])
        out.append(s)
        i = go[s, i]
    return text(reversed(out)) or "e"

base = np.array(sorted(base), dtype=np.int32)
ia, iz, iv = [int(np.searchsorted(base, index[point(t)])) for t in (a, z, v)]
assert [ell[base[i]] for i in (ia, iz, iv)] == [5, 8, 14]
base_q = None
hist = [Counter() for _ in ntails]
covers = Counter()
checked = Counter()
best = None

def test(u, I, fiber):
    global base_q, best
    k = len(u)
    L = len(v) + k
    # Incoming higher endpoints are exactly the rows listing the lower endpoint.
    D = down[I, :L]
    incoming = np.bincount(D.ravel(), minlength=N+1)
    def degree(ids):
        return ell[ids] + incoming[ids]
    assert np.all(degree(I) >= L)
    assert np.all(ell[fiber] == ell[base] + k)
    qfiber = degree(fiber) - L
    if not u:
        base_q = qfiber.copy()
        assert base_q[ia] == 0 and base_q[iz] == 1
    else:
        assert np.array_equal(qfiber, base_q)
    A, Z, W = map(int, fiber[[ia, iz, iv]])
    assert ell[W] == L and degree(Z) == L+1
    checked[k] += 1

    ds = down[A, :ell[A]]
    outside = ds[~np.isin(ds, fiber)]
    assert len(outside) == k and len(set(ds.tolist())) == ell[A]
    xs = outside[ell[outside] == ell[A]-1]
    covers[k] += len(xs)
    for x in xs[degree(xs) == L]:
        star = I[np.any(D == x, axis=1)]
        assert len(star) == L-ell[x] == 10 and ell[Z]-ell[x] == 4
        degs = degree(star)
        n = int(np.count_nonzero(degs > L))
        hist[k][n] += 1
        key = (n, k, text(u), spelling(x))
        if best is None or key < best[0]:
            best = (key, {
                "u": text(u), "w": text(v+u), "x": spelling(x),
                "middle": text(a+u), "z": text(z+u),
                "interval_size": len(I), "top_length": L,
                "d(x)": int(degree(x)), "d(z)": int(degree(Z)),
                "all_upward_neighbors_and_degrees":
                    sorted((spelling(y), int(d)) for y, d in zip(star, degs))
            })
    for s in children[u]:
        moved = go[s, I]
        assert np.all(moved >= 0)
        test(u+(s,), np.union1d(I, moved), go[s, fiber])

test((), base, base)
print("k | tails | outside lower covers | zero covers | detectors:frequency among zeros")
for k in range(1, 11):
    assert checked[k] == ntails[k]
    print(k, checked[k], covers[k], sum(hist[k].values()), dict(sorted(hist[k].items())))
print("Protected fiber:", len(base), "degrees checked per tail; q(A)=0, q(Z)=1 throughout.")
print("Minimum-detector example:", None if best is None else best[1])
```
