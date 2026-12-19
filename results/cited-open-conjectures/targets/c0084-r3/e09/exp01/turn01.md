```python
import time
import numpy as np

start = time.monotonic()
adj = ((1,), (0, 2), (1, 3, 5), (2, 4), (3,), (2,))
J0 = 42  # nodes 2,4,6
A = 2 * np.eye(6, dtype=np.int32)
for i in range(6):
    A[i, list(adj[i])] = -1

# Enumerate W on the regular weight rho, in Dynkin coordinates.
points = [(1,) * 6]
index = {points[0]: 0}
length, parent, gen, left = [0], [0], [0], []
for u, p in enumerate(points):
    row = []
    for i in range(6):
        v = list(p)
        v[i] = -p[i]
        for j in adj[i]:
            v[j] += p[i]
        v = tuple(v)
        k = index.get(v)
        if k is None:
            k = len(points)
            index[v] = k
            points.append(v)
            length.append(length[u] + 1)
            parent.append(u)
            gen.append(i)
        row.append(k)
    left.append(row)
N = len(points)
L = np.array(left, dtype=np.int32)
del left
h, par, g = (np.array(a, dtype=np.int32) for a in (length, parent, gen))
levels = [np.flatnonzero(h == k) for k in range(int(h.max()) + 1)]
assert N == 51840 and len(levels) == 37
R = np.empty_like(L)
R[0] = L[0]
for v in levels[1:]:
    R[v] = L[R[par[v]], g[v, None]]
dr = ((h[R] < h[:, None]) @ (1 << np.arange(6))).astype(np.int32)

# Close the simple left reflections under simple conjugation.
perms = [L[:, i] for i in range(6)]
reflection_ids = set(L[0].tolist())
for t in perms:
    for i in range(6):
        k = int(L[t[L[0, i]], i])
        if k not in reflection_ids:
            reflection_ids.add(k)
            perms.append(L[t[L[:, i]], i])
T = np.column_stack(perms)
del perms
assert T.shape == (N, 36)
assert np.array_equal((h[T] < h[:, None]).sum(axis=1), h)
updr = np.where(h[T] > h[:, None], dr[T], -1).astype(np.int8)

def word(u):
    out = []
    while u:
        out.append(gen[u])
        u = parent[u]
    return out

def display(u):
    return ''.join(str(i + 1) for i in word(u)) or 'e'

def readword(text, u=0):
    for c in text:
        u = int(R[u, int(c) - 1])
    return u

def subideal(w):
    inside = np.zeros(N, dtype=bool)
    inside[0] = True
    for i in word(w):
        inside |= inside[R[:, i]]
    return inside

def upset(x):
    reached = np.zeros(N, dtype=bool)
    reached[x] = True
    for k in range(length[x] + 1, 37):
        v = levels[k]
        ys = T[v]
        reached[v] = np.any(reached[ys] & (h[ys] == k - 1), axis=1)
    return reached

# An independent enumeration for direct certificates: positive roots in
# simple-root coordinates, acting by the root reflection formula on u*rho.
roots = [tuple(int(i == j) for j in range(6)) for i in range(6)]
rootset = set(roots)
for b in roots:
    for i in range(6):
        a = list(b)
        a[i] = -b[i] + sum(b[j] for j in adj[i])
        a = tuple(a)
        if a not in rootset:
            rootset.add(a)
            roots.append(a)
roots = np.array(sorted(b for b in roots if min(b) >= 0), dtype=np.int32)
assert roots.shape == (36, 6)
dynkinroots = roots @ A

def direct_images(u):
    p = np.array(points[u], dtype=np.int32)
    weights = p - (roots @ p)[:, None] * dynkinroots
    ys = np.array([index[tuple(v)] for v in weights], dtype=np.int32)
    assert np.array_equal(np.sort(ys), np.sort(T[u]))
    return ys

def eligible_list(x, w, J, iw):
    out = []
    for root, y in zip(roots, direct_images(x)):
        y = int(y)
        if iw[y] and length[y] > length[x] and (int(dr[y]) & J) == J:
            out.append((tuple(root.tolist()), display(y), length[y],
                        int(iw[direct_images(y)].sum())))
    return out

def certificate(x, w, J):
    iw = subideal(w)
    assert iw[x] and (int(dr[x]) & int(dr[w]) & J) == J
    dx = int(iw[direct_images(x)].sum())
    assert dx == length[w]
    choices = np.flatnonzero(upset(x) & iw & (iw[T].sum(axis=1) > length[w]))
    z = int(choices[0])
    dz = int(iw[direct_images(z)].sum())
    assert subideal(z)[x] and iw[z] and dz > length[w]
    ys = eligible_list(x, w, J, iw)
    assert all(d == length[w] for _, _, _, d in ys)
    print("COUNTEREXAMPLE nodes", [i + 1 for i in range(6) if J >> i & 1],
          "w,x,z", display(w), display(x), display(z),
          "lengths", (length[w], length[x], length[z]), "dx,dz", (dx, dz),
          "eligible (left root, word, length, degree)", ys, flush=True)

wref = readword("135", int(levels[-1][0]))
xref = readword("4236345234123612345343121")
iref = subideal(wref)
incomparable = ~(iref | upset(wref))
nonfixed = np.array([p[0] != p[4] or p[1] != p[3] for p in points])
baseline = eligible_list(xref, wref, J0, iref)
print("near-miss independent check: length(w),length(x),degree(x),eligible",
      length[wref], length[xref], int(iref[direct_images(xref)].sum()),
      baseline, flush=True)
assert len(baseline) == 1 and baseline[0][2:] == (26, 34)

subsets = [[j for j in range(64) if (j & d) == j] for d in range(64)]
first = np.array([(m & -m).bit_length() - 1 for m in range(64)])
need_count, unique_count = [0] * 64, [0] * 64
inc_counts = [0] * 4  # need, unique, need with nonfixed x, unique with nonfixed x
inc_active_tops = 0

def bitpack(a):
    return int.from_bytes(np.packbits(a, bitorder='little').tobytes(), 'little')

def scan(D):
    global inc_active_tops
    # Use the coarsest quotient for this top. Afterwards expand every
    # marked zero fiber to inspect the actual elements for every smaller J.
    tops = np.flatnonzero(dr == D)
    ma = np.flatnonzero((dr & D) == D).astype(np.int32)
    n, m = len(ma), len(tops)
    if m == 0:
        return
    q = np.full(N, -1, dtype=np.int32)
    q[ma] = np.arange(n)
    for v in reversed(levels):
        v = v[q[v] == -1]
        q[v] = q[R[v, first[D & ~dr[v]]]]
    assert np.all(q >= 0)
    images = T[ma]
    orbit = q[images]
    assert np.all((orbit == np.arange(n)[:, None]).sum(axis=1) == h[ma[0]])
    iscover = (ma[orbit] == images) & (h[images] == h[ma, None] + 1)
    src, col = np.nonzero(iscover)
    upper = [[] for _ in range(n)]
    for a, b in zip(src.tolist(), orbit[src, col].tolist()):
        upper[a].append(b)

    def close(bits):
        for a in reversed(range(n)):
            v = bits[a]
            for b in upper[a]:
                v |= bits[b]
            bits[a] = v
        return bits

    # Each bit represents a different top with descent set exactly D.
    inside = [0] * n
    for k, a in enumerate(q[tops]):
        inside[a] = 1 << k
    close(inside)
    k = m // 2
    probe = np.array([bool(v & (1 << k)) for v in inside])
    assert np.array_equal(probe[q], subideal(int(tops[k])))
    nbytes = (m + 7) // 8
    raw = b''.join(v.to_bytes(nbytes, 'little') for v in inside)
    U = np.unpackbits(np.frombuffer(raw, np.uint8).reshape(n, nbytes),
                      axis=1, count=m, bitorder='little')
    threshold = h[tops].astype(np.uint8)
    positive = []
    step = max(32, min(1024, 262144 // m))
    for lo in range(0, n, step):
        im = orbit[lo:lo + step]
        deg = U[im[:, 0]]
        for k in range(1, 36):
            deg += U[im[:, k]]
        member = U[lo:lo + step]
        assert not np.any(member & (deg < threshold))
        masks = np.packbits(member & (deg > threshold), axis=1, bitorder='little')
        positive.extend(int.from_bytes(row, 'little') for row in masks)
    del U, raw, inside
    marked = close(positive.copy())
    needed = [v & ~p for v, p in zip(marked, positive)]
    fibers = np.argsort(q, kind='stable').reshape(n, -1)
    incmask = bitpack(incomparable[tops]) if (D & J0) == J0 else 0
    active_inc = 0

    for a, required in enumerate(needed):
        if not required:
            continue
        hits = [(t, positive[b] & required) for t, b in enumerate(orbit[a])
                if positive[b] & required]
        nr = required.bit_count()
        inc = required & incmask
        ni = inc.bit_count()
        for xx in fibers[a]:
            x = int(xx)
            C = D & int(dr[x])
            seen, twice = [0] * 64, [0] * 64
            for t, p in hits:
                dy = int(updr[x, t])  # actual tx upward, actual right descents
                if dy >= 0:
                    for j in subsets[C & dy]:
                        twice[j] |= seen[j] & p
                        seen[j] |= p
            for j in subsets[C]:
                missing = required & ~seen[j]
                if missing:
                    k = (missing & -missing).bit_length() - 1
                    certificate(x, int(tops[k]), j)
                    return False
                need_count[j] += nr
                unique_count[j] += (required & ~twice[j]).bit_count()
            if inc and (C & J0) == J0:
                nu = (inc & ~twice[J0]).bit_count()
                inc_counts[0] += ni
                inc_counts[1] += nu
                if nonfixed[x]:
                    inc_counts[2] += ni
                    inc_counts[3] += nu
                active_inc |= inc
    inc_active_tops += active_inc.bit_count()
    return True

order = sorted(range(64), key=lambda d: ((d & J0) != J0, -d.bit_count(), d))
for it, D in enumerate(order, 1):
    if scan(D) is False:
        break
    if it == 8:
        print("all tops for J={2,4,6}: need,unique",
              need_count[J0], unique_count[J0],
              "incomparable-top counts", inc_counts,
              "incomparable tops with cases", inc_active_tops, flush=True)
    if it % 8 == 0:
        print("finished descent sets", it, "elapsed seconds",
              round(time.monotonic() - start, 1), flush=True)
else:
    print("EXHAUSTED E6. By |J|: (top incidences, zero bottoms needing detection, exactly one)")
    for r in range(7):
        js = [j for j in range(64) if j.bit_count() == r]
        print(r, sum(int(np.count_nonzero((dr & j) == j)) for j in js),
              sum(need_count[j] for j in js), sum(unique_count[j] for j in js))
    print("total need, unique, failures:", sum(need_count), sum(unique_count), 0)
    print("by mask 0..63, need:", need_count)
    print("by mask 0..63, unique:", unique_count)
```
