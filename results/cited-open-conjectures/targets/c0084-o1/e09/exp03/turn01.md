```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product

# (a,b,c,p) acts by v -> (a,b,c) + P[p] v; P uses signed rows.
P = [tuple(i*s for i, s in zip(pi, signs))
     for pi in permutations((1, 2, 3)) for signs in product((1, -1), repeat=3)]
pid = {p: i for i, p in enumerate(P)}

def act(p, v):
    return tuple(v[i-1] if i > 0 else -v[-i-1] for i in p)

M = [[pid[act(p, q)] for q in P] for p in P]
I = pid[(1, 2, 3)]
E = (0, 0, 0, I)
S = [pid[p] for p in [(-2, -1, 3), (2, 1, 3), (1, 3, 2), (1, 2, -3)]]
A = [act(p, (1, 1, 0)) for p in P]  # s0 reflects in x1+x2=1
rows = [tuple(abs(i)-1 for i in p) + tuple(1 if i > 0 else -1 for i in p)
        for p in P]

def mul(u, v):
    a, b, c, p = u
    i, j, k, f, g, h = rows[p]
    return a+f*v[i], b+g*v[j], c+h*v[k], M[p][v[3]]

def right(u, s):
    a, b, c, p = u
    if s == 0:
        i, j, k = A[p]
        a, b, c = a+i, b+j, c+k
    return a, b, c, M[p][S[s]]

def left(s, u):
    a, b, c, p = u
    if s == 0: a, b, c = 1-b, 1-a, c
    elif s == 1: a, b = b, a
    elif s == 2: b, c = c, b
    else: c = -c
    return a, b, c, M[S[s]][p]

def forms(v):
    a, b, c = v
    return a, b, c, a-b, a+b, a-c, a+c, b-c, b+c

F = [tuple(z < 0 for z in forms(act(p, (3, 2, 1)))) for p in P]

@cache
def length(u):
    a, b, c, p = u
    f = F[p]
    return (abs(a-f[0]) + abs(b-f[1]) + abs(c-f[2])
            + abs(a-b-f[3]) + abs(a+b-f[4]) + abs(a-c-f[5])
            + abs(a+c-f[6]) + abs(b-c-f[7]) + abs(b+c-f[8]))

@cache
def peel(u):
    l = length(u)
    for s in range(4):
        v = right(u, s)
        if length(v) == l-1:
            return s, v
    raise AssertionError(("no right descent", u))

def deletions(v):
    u, suffix = v, E
    while u != E:
        s, a = peel(u)
        yield mul(a, suffix)  # v = a s suffix
        suffix = left(s, suffix)
        u = a
    assert suffix == v

# Independent reflection test: if u=t_m p, the reflection images for
# finite root alpha are exactly t_(m+j alpha^vee) s_alpha p, j integral.
roots = []
for i in range(3):
    r, h = [1, 2, 3], [0, 0, 0]
    r[i], h[i] = -r[i], 2
    roots.append((i, tuple(h), pid[tuple(r)]))
    for j in range(i+1, 3):
        for sign in (-1, 1):
            r, h = [1, 2, 3], [0, 0, 0]
            r[i], r[j] = -sign*(j+1), -sign*(i+1)
            h[i], h[j] = 1, sign
            roots.append((i, tuple(h), pid[tuple(r)]))

def display(u):
    return (u[:3], P[u[3]])

def run(n):
    length.cache_clear()
    peel.cache_clear()
    H = (-n, 1-n, -1, pid[(-1, -2, -3)])  # w0 t_lambda
    w = left(1, right(H, 3))
    L = length(H)
    assert (length((n, n-1, 1, I)), L, length(w)) == (8*n-2, 8*n+7, 8*n+5)

    # Cover descent generates the layers; all single deletions, reduced
    # or not, contribute to the reverse adjacency lists.
    layers = [[H]]
    old = defaultdict(list)
    for d in range(9):
        nxt = set()
        for v in layers[d]:
            down = list(deletions(v))
            assert len(set(down)) == len(down) == L-d
            for u in down:
                k = L-length(u)
                assert k > d and (k-d) % 2 == 1
                if k <= 9:
                    old[u].append(v)
                    if k == d+1:
                        nxt.add(u)
        layers.append(sorted(nxt))
    hd = {u: d for d, layer in enumerate(layers) for u in layer}
    assert set(old) <= hd.keys() and hd[w] == 2

    # Compare every computed old star with an independent affine-root scan.
    # B is measured from the enumerated layers, not a superregularity bound.
    B = max(abs(a) for u in hd for a in u[:3])
    for u, d in hd.items():
        a, b, c, p = u
        direct = set()
        for i, (f, g, h), r in roots:
            step = (f, g, h)[i]
            lo, hi = -((B+u[i])//step), (B-u[i])//step
            pp = M[r][p]
            for j in range(lo, hi+1):
                v = (a+j*f, b+j*g, c+j*h, pp)
                if hd.get(v, 10) < d:
                    direct.add(v)
        assert direct == set(old[u]), ("root/deletion disagreement", display(u))
    qH = {u: len(old[u])-d for u, d in hd.items()}
    assert min(qH.values()) == 0

    # I_w is contained in I_H. Keep precisely the vertices reachable
    # from w by downward covers; then restrict the FULL old adjacency.
    wl = [[w]]
    for d in range(1, 8):
        prev = set(wl[-1])
        wl.append([u for u in layers[d+2] if any(v in prev for v in old[u])])
    wd = {u: d for d, layer in enumerate(wl) for u in layer}
    up = {u: sorted(v for v in old[u] if v in wd) for u in wd}
    q = {u: len(up[u])-d for u, d in wd.items()}
    assert min(q.values()) == 0
    assert all(len(old[u])-len(up[u]) == qH[u]+2-q[u] for u in wd)

    target, link, trans = {}, {}, {}
    marked = []
    transitions, detector_counts, marked_old_q = Counter(), Counter(), Counter()
    zero_transitions = [0]*4
    ranks = []
    for d, layer in enumerate(wl):
        zero = mark = fail = 0
        for u in layer:
            if q[u] > 0:
                target[u] = u
                continue
            zero += 1
            # removed old positive / surviving but regularized /
            # surviving positive / newly positive (formerly regular).
            counts = (
                sum(qH[v] > 0 and v not in wd for v in old[u]),
                sum(qH[v] > 0 and q[v] == 0 for v in up[u]),
                sum(qH[v] > 0 and q[v] > 0 for v in up[u]),
                sum(qH[v] == 0 and q[v] > 0 for v in up[u]),
            )
            for i, k in enumerate(counts):
                zero_transitions[i] += k
            for v in up[u]:
                if wd[v] == d-1 and v in target:
                    link[u], target[u] = v, target[v]
                    break
            if u not in target:
                assert counts[2]+counts[3] == 0
                continue
            marked.append(u)
            trans[u] = counts
            transitions[counts] += 1
            marked_old_q[qH[u]] += 1
            detectors = counts[2]+counts[3]
            detector_counts[detectors] += 1
            mark += 1
            fail += detectors == 0
        ranks.append((len(layer), zero, mark, fail))

    print("\nn =", n, "H,w =", display(H), display(w), "lengths =", (L, L-2))
    print("H layer sizes, coranks 0..9:", [len(layer) for layer in layers])
    print("w rows (total,zero,marked,fail), coranks 0..7:", ranks)
    print("marked: detector-count histogram:", sorted(detector_counts.items()))
    print("marked: old-start-defect histogram:", sorted(marked_old_q.items()))
    print("marked: (removed,regularized,retained,newly positive) -> starts:",
          sorted(transitions.items()))
    print("all zero starts: same four incidence totals:", zero_transitions)
    if marked:
        def score(u):
            gaps = [wd[u]-wd[v] for v in up[u] if q[v] > 0]
            return len(gaps), -min(gaps, default=100), -sum(trans[u][:2]), u
        u = min(marked, key=score)
        chain = [u]
        while chain[-1] in link:
            chain.append(link[chain[-1]])
        assert chain[-1] == target[u] and q[chain[-1]] > 0
        def row(v):
            return display(v), length(v), len(up[v]), q[v], qH[v]
        print("sample (prioritizing failures), rows=(element,length,#up_w,q_w,q_H)")
        print("cover chain x..positive z:", [row(v) for v in chain])
        print("complete new upward star of x:", [row(v) for v in up[u]])
        print("removed old positive neighbors (element,length,#up_H,q_H):",
              [(display(v), length(v), len(old[v]), qH[v])
               for v in sorted(old[u]) if v not in wd and qH[v] > 0])
    print(flush=True)

for n in (3, 5, 8):
    run(n)
```
