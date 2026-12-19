```python
from itertools import product, permutations
from collections import Counter, defaultdict

V = list(product(range(-5, 6), repeat=3))
idx = {v: i for i, v in enumerate(V)}
O = idx[(0, 0, 0)]
U = [tuple(a*b for a, b in zip(p, s))
     for p in permutations((1, 2, 3)) for s in product((1, -1), repeat=3)]
uid = {u: i for i, u in enumerate(U)}
# (i,-1,0) denotes 2e_i; (i,j,s) denotes e_i+s e_j.
R = [(i, -1, 0) for i in range(3)] + [
    (i, j, s) for i in range(3) for j in range(i+1, 3) for s in (-1, 1)]

def pairing(v, r):
    i, j, s = r
    return 2*v[i] if j < 0 else v[i]+s*v[j]

def inverted(u, r):
    i, j, s = r
    return u[i] < 0 if j < 0 or abs(u[i]) < abs(u[j]) else s*u[j] < 0

def reflect_rows(u, r):
    i, j, s = r
    p = list(u)
    if j < 0:
        p[i] = -u[i]
    else:
        p[i], p[j] = -s*u[j], -s*u[i]
    return tuple(p)

def simple(v, g):
    a, b, c = v
    return ((1-a, b, c), (b, a, c), (a, c, b), (a, b, -c))[g]

G = [[idx.get(simple(v, g), -1) for v in V] for g in range(4)]
inv = [[int(inverted(u, r)) for r in R] for u in U]
flip = [[uid[reflect_rows(u, r)] for r in R] for u in U]
H = [[pairing(v, r) for r in R] for v in V]
# Iwahori-Matsumoto length of t^v u.
length = [[sum(abs(h-b) for h, b in zip(hv, bits)) for bits in inv] for hv in H]
ell = [max(row) for row in length]
F = [row.index(m) for row, m in zip(length, ell)]
assert all(row.count(m) == 1 and m-min(row) == 9 for row, m in zip(length, ell))

# A reduced word for the minimal lift, and projections of ALL its subwords.
# The same projected set results after appending the finite longest word.
order = sorted(range(len(V)), key=lambda x: (ell[x], V[x]))
word, ideal, mask = {}, {}, {}
for x in order:
    if x == O:
        word[x], ideal[x] = (), {O}
    else:
        g, p = next((g, G[g][x]) for g in range(4)
                    if G[g][x] >= 0 and ell[G[g][x]] == ell[x]-1)
        word[x] = (g,) + word[p]
        ideal[x] = ideal[p] | {G[g][v] for v in ideal[p]}
        assert -1 not in ideal[x]
    mask[x] = sum(1 << v for v in ideal[x])

def subpositions(x, z):
    out = []
    for pos, g in enumerate(word[z], 1):
        p = G[g][x]
        if p >= 0 and ell[p] == ell[x]-1:
            out.append(pos)
            x = p
    assert x == O
    return out

edges = [[] for _ in V]
for x, v in enumerate(V):
    for h, (i, j, s) in enumerate(R):
        fu = flip[F[x]][h]
        for step in (1, -1):
            p = list(v)
            k = 0
            while True:
                k += step
                p[i] += step
                if j >= 0:
                    p[j] += s*step
                y = idx.get(tuple(p))
                if y is None:
                    break
                edges[x].append((y, h, k, length[y][fu], fu == F[y]))

shape = [tuple(sorted(map(abs, v), reverse=True)) for v in V]
orbit_size = Counter(shape)
stats = defaultdict(Counter)
signals = defaultdict(list)
shown = set()

def show(label, x, z, w, lam, P, deg, eligible):
    if label in shown:
        return
    shown.add(label)
    print(label, "lambda", lam, "finite longest suffix = 323212321")
    for role, v in (("x", x), ("z", z), ("w", w)):
        counts = Counter(h for y, h, k, l, m in edges[v] if y in P)
        print(role, V[v], "finite rows", U[F[v]], "ell", ell[v], "degree", deg[v],
              "nine strings", [counts[h] for h in range(9)],
              "minimal word", ''.join(map(str, word[v])))
    print("minimal subword positions x in z, z in w:", subpositions(x,z), subpositions(z,w))
    print("ALL eligible (root index 0..8, affine level, target, length, degree):",
          [(h, H[x][h]+k, V[y], l, deg[y]) for y,h,k,l,m in eligible])

for a in range(6):
    for b in range(a+1):
        for c in range(b+1):
            lam = (a,b,c)
            w = idx[(-a,-b,-c)]
            P = {v for v,(i,j,k) in enumerate(shape)
                 if i <= a and i+j <= a+b and i+j+k <= a+b+c}
            assert P == ideal[w] and ell[w] == 9+6*a+4*b+2*c
            deg = {v: 9+sum(y in P for y, *_ in edges[v]) for v in P}
            assert min(deg.values()) == ell[w]
            pos = {v for v in P if deg[v] > ell[w]}
            below_pos = 0
            for z in pos:
                below_pos |= mask[z]
            st = stats[a]
            st.update(tops=1, pairs=len(P), zero=len(P)-len(pos))
            for x in order:
                if x not in P or x in pos:
                    continue
                ee = [e for e in edges[x] if e[0] in P]
                up = [e for e in ee if e[3] > ell[x]]
                assert len(up) == ell[w]-ell[x]
                eligible = [e for e in up if e[4]]
                linepos = any(e[0] in pos for e in ee)
                ordinary = any(e[0] in pos for e in up)
                hit = any(e[0] in pos for e in eligible)
                above = bool((below_pos >> x) & 1)
                assert not ordinary or above
                st.update(line=int(linepos), ordinary=int(ordinary), eligible=int(hit),
                          above=int(above), fail=int(above and not hit))
                if linepos and not hit:
                    signals[lam,shape[x]].append(x)
                if above:
                    tag = "COUNTEREXAMPLE" if not hit else "positive eligible control"
                    if tag not in shown:
                        z = min((z for z in pos if x in ideal[z]), key=lambda v:(ell[v],V[v]))
                        show(tag, x,z,w,lam,P,deg,eligible)
            if lam == (2,0,0):
                print("parity control, degrees at 0 and e1:", deg[O],deg[idx[(1,0,0)]])

for a, st in stats.items():
    print("a =", a, dict(st))
print("total", dict(sum(stats.values(), Counter())))
# Compress the requested signal records by signed-permutation orbit only
# when every point of that orbit was independently found to be a signal.
print("signal pairs:", sum(map(len, signals.values())),
      "distinct (lambda,base shape):", len(signals))
for lam in sorted({key[0] for key in signals}):
    print("signal", lam, [(sh, "all" if len(xs)==orbit_size[sh] else [V[x] for x in xs])
                           for (la,sh),xs in sorted(signals.items()) if la==lam])
```
