```python
from collections import Counter, defaultdict
from functools import cache

# p_i = <w^{-1} rho, alpha_i^vee>, with rho regular and all initial labels 1.
# Thus p identifies w, and p_i < 0 detects a right descent.
E = (1, 1, 1, 1, 1)
J = (1, 3, 4)
blocks = {"A": J, "2": (2,), "0": (0,)}

@cache
def step(p, i):
    a, b, c, d, e = p
    if i == 2:
        return (a+c, b+c, -c, d+c, e+c)
    v = list(p)
    v[2] += p[i]
    v[i] = -p[i]
    return tuple(v)

def walk(word, p=E):
    for i in word:
        p = step(p, i)
    return p

@cache
def red(p):
    if p == E:
        return ()
    i = next(i for i in range(5) if p[i] < 0)
    return red(step(p, i)) + (i,)

def maximal(p):
    return all(p[i] < 0 for i in J)

def rot(p):
    return (p[0], p[4], p[2], p[1], p[3])

def expand(f):
    return tuple(i for k in f for i in blocks[k])

def interval(p):
    vertices = {E}
    for i in red(p):
        vertices |= {step(v, i) for v in vertices}
    return vertices

def embedding(u, v):
    # Right-to-left subword test; return 1-based positions in red(v).
    pos = []
    r = red(v)
    for k in range(len(r)-1, -1, -1):
        if u[r[k]] < 0:
            pos.append(k+1)
            u = step(u, r[k])
    return tuple(reversed(pos)) if u == E else None

@cache
def down(v):
    r = red(v)
    ends = tuple(walk(r[:i] + r[i+1:]) for i in range(len(r)))
    assert len(set(ends)) == len(r)
    assert all(len(red(u)) < len(r) for u in ends)
    return ends

def text(v):
    return "".join(map(str, red(v))) or "e"

# Do not impose the ambient length cutoff on intermediate folded words.
fold = {E: ""}
front = [E]
for depth in range(8):
    nxt = []
    for v in front:
        for k, block in blocks.items():
            u = walk(block, v)
            if u not in fold:
                fold[u] = fold[v] + k
                nxt.append(u)
    front = nxt

tops = sorted((v for v in fold if maximal(v) and len(red(v)) <= 15),
              key=lambda v: (len(red(v)), fold[v]))
conj = {}
for g in fold.values():
    if len(g) <= 3:
        r = expand(g)
        h = walk(r + J + r[::-1])
        conj.setdefault(h, g or "e")

counts = Counter()
move_degrees = Counter()
detector_hist = Counter()
records = []
rise_example = None
for w in tops:
    V = interval(w)
    L = len(red(w))
    deg = dict.fromkeys(V, 0)
    up = defaultdict(list)
    for v in V:
        for u in down(v):
            assert u in V
            deg[v] += 1
            deg[u] += 1
            up[u].append(v)
    assert deg[w] == L and min(deg.values()) >= L
    assert all(deg[v] == deg[step(v, j)] for v in V for j in J)
    counts["interval_vertices_with_multiplicity"] += len(V)
    positive = sorted((v for v in V if deg[v] > L and maximal(v)),
                      key=lambda v: (len(red(v)), red(v)))
    for x in sorted((v for v in V if rot(v) == v and maximal(v)), key=red):
        counts["fixed_maximal_xw"] += 1
        qx = deg[x] - L
        assert (deg[x] - sum(rot(y) == y for y in (*down(x), *up[x]))) % 3 == 0
        if not qx:
            counts["zero_xw"] += 1
        moves = []
        for h, g in conj.items():
            z = walk(red(x), h)  # left multiplication by h = g A g^{-1}
            if z not in V or len(red(z)) <= len(red(x)) or embedding(x, z) is None:
                continue
            assert embedding(z, w) is not None and rot(z) == z and z not in up[x]
            qz = deg[z] - L
            move_degrees[qx, qz] += 1
            if qz > qx and rise_example is None:
                rise_example = (fold[w], text(x), g, text(z), L, deg[x], deg[z])
            if not qx and qz:
                moves.append((z, g))
        if qx:
            continue
        if moves:
            counts["zero_xw_with_positive_folded_move"] += 1
            counts["zero_to_positive_folded_triples"] += len(moves)
            z, g = moves[0]
        else:
            # Control on the same x,w: by Lemma 6.1 a positive witness can
            # always be lifted to a positive maximal witness.
            z = next((v for v in positive if embedding(x, v) is not None), None)
            if z is None:
                continue
            g = None
        counts["zero_xw_with_positive_anywhere"] += 1
        eligible = {y for y in up[x] if maximal(y)}
        groups = []
        while eligible:
            y = min(eligible, key=red)
            orb = {y, rot(y), rot(rot(y))}
            assert orb <= eligible and len({deg[u] for u in orb}) == 1
            eligible -= orb
            groups.append((deg[y]-L, tuple(sorted(map(text, orb)))))
        fixed_det = sum(q > 0 and len(o) == 1 for q, o in groups)
        triple_det = sum(q > 0 and len(o) == 3 for q, o in groups)
        detector_hist[bool(moves), fixed_det, triple_det] += 1
        fail = fixed_det + triple_det == 0
        if fail:
            counts["counterexamples"] += 1
        records.append(dict(
            fail=fail, w_fold=fold[w], w=text(w), x=text(x), z=text(z), g=g,
            lengths=(len(red(x)), len(red(z)), L), degrees=(deg[x], deg[z]),
            x_in_z=embedding(x,z), z_in_w=embedding(z,w),
            orbit_defect_and_members=groups))

print("folded_ball_size", len(fold), "distinct_conjugates", list(conj.values()))
print("tops_by_ambient_length", sorted(Counter(len(red(w)) for w in tops).items()))
print("number_of_tops", len(tops), "counts", dict(counts))
print("admissible_folded_triples_by_(qx,qz)", sorted(move_degrees.items()))
print("positive_witness_pairs_by_(has_folded_witness,fixed_detector_orbits,triple_detector_orbits)",
      sorted(detector_hist.items()))
print("first_strict_folded_rise_(w_fold,x,g,z,L,dx,dz)", rise_example)
ordered = sorted(records, key=lambda a: (not a["fail"], a["g"] is None,
                  sum(len(o) for q,o in a["orbit_defect_and_members"] if q),
                  a["lengths"][2], a["w"], a["x"]))
for a in ordered[:max(5, min(30, sum(r["g"] is not None for r in records)))]:
    print("orbit_record", a)
```
