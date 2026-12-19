```python
from collections import Counter
from itertools import combinations, product

def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b

def minimal_caps(edges, triples):
    # Besides hitting these proper SCCs, a cap needs at least three vertices.
    hs = []
    for h in sorted(set(edges), key=int.bit_count):
        if not any((g & h) == g for g in hs):
            hs.append(h)
    small = triples
    for h in hs:
        small = [t for t in small if t & h]
    if len(hs) < 4:
        return small
    family = {0}
    for j, h in enumerate(hs):
        keep = {t for t in family if t & h}
        for t in family - keep:
            for b in bits(h):
                u = t | b
                private = 0
                for g in hs[:j+1]:
                    hit = u & g
                    if hit and not (hit & (hit-1)):
                        private |= hit
                if private == u:
                    keep.add(u)
        family = keep
    return small + [t for t in family if t.bit_count() > 3]

# Restricted-growth words enumerate equalities of omitted labels, up to S_3.
words = {d: [w for w in product(range(3), repeat=d)
             if all(x <= 1 + max(w[:j], default=-1) for j, x in enumerate(w))]
         for d in range(5)}

def run(name, tree):
    m = 1 + max(max(e) for e in tree)
    n = 6*m
    U = (1 << n)-1
    adj = [[] for _ in range(m)]
    for i, j in tree:
        adj[i].append(j)
        adj[j].append(i)
    directions = [(i, j) for i in range(m) for j in sorted(adj[i])]
    branch = {}
    for i, j in directions:
        stack, seen = [j], {i, j}
        mask = 0
        while stack:
            a = stack.pop()
            mask |= 63 << (6*a)
            for b in adj[a]:
                if b not in seen:
                    seen.add(b)
                    stack.append(b)
        branch[i, j] = mask

    triples = [sum(1 << v for v in vs) for vs in combinations(range(n), 3)]
    hist = Counter()
    stats = Counter()
    first_unresolved = None

    def profiles(weak, reverse):
        lists = [[j for j in sorted(adj[i])
                  if ((j, i) if reverse else (i, j)) in weak] for i in range(m)]
        for ws in product(*(words[len(js)] for js in lists)):
            hs, force, either = [], 0, 0
            for i, (js, w) in enumerate(zip(lists, ws)):
                base = 6*i + (0 if reverse else 3)
                for a in range(3):
                    vertex = 1 << (base+a)
                    group = [j for j, x in zip(js, w) if x == a]
                    live = len(adj[i])-len(group)
                    if live == 0:
                        force |= vertex
                    elif live == 1:
                        either |= vertex
                    if not group:
                        continue
                    # Delete the two other vertices of this Y_i (X_i in reverse).
                    # The sink is a singleton if every exit is lost; otherwise
                    # it is the component on i's side, minus the deleted pair.
                    if live == 0:
                        h = vertex
                    else:
                        h = U ^ sum(branch[i, j] for j in group)
                        h = (h & ~(7 << base)) | vertex
                    hs.append(h)
            caps = minimal_caps(hs, triples)
            hist.update(t.bit_count() for t in caps)
            yield ws, force, either, caps

    for p in range(1, 1 << len(directions)):
        weak = {e for j, e in enumerate(directions) if (p >> j) & 1}
        ins = list(profiles(weak, False))
        outs = list(profiles(weak, True))
        for (wi, fi, ei, Is), (wo, fo, eo, Os) in product(ins, outs):
            stats["profiles"] += 1
            stats["minimal_pairs"] += len(Is)*len(Os)
            force, either = fi | fo, ei | eo
            # A degree-two vertex needs both attachments; (3,3) needs either.
            cost = 2*force.bit_count() + either.bit_count()
            imax = max(map(int.bit_count, Is))
            omax = max(map(int.bit_count, Os))
            if imax + omax < cost:
                continue
            AA = [t for t in Is if (t & force) == force and t.bit_count()+omax >= cost]
            BB = [t for t in Os if (t & force) == force and t.bit_count()+imax >= cost]
            if not AA or not BB:
                continue

            # For a->b in a leaf triangle, test three alternate paths:
            # via its third vertex, via z, and via the neighboring index.
            # The last exists for an X triangle if b has an external predecessor,
            # and for a Y triangle if a has an external successor. This test
            # does not depend on which two surviving labels a matching pairs.
            bypass = []
            for i in range(m):
                if len(adj[i]) == 1:
                    for side in (0, 3):
                        vs = [1 << (6*i+side+j) for j in range(3)]
                        for a in vs:
                            for b in vs:
                                if a != b and not ((b if side == 0 else a) & force):
                                    bypass.append((a, b))
            for I in AA:
                need = either & ~I
                badheads = 0
                for a, b in bypass:
                    if I & a:
                        badheads |= b
                for O in BB:
                    if (O & need) != need or I.bit_count() == O.bit_count() == 3:
                        continue
                    stats["degree_survivors"] += 1
                    if O & badheads:
                        stats["redundant_leaf_arc"] += 1
                    else:
                        stats["unresolved"] += 1
                        if first_unresolved is None:
                            first_unresolved = (sorted(weak), wi, wo, I, O)

    print(name, "profiles, minimal pairs, degree survivors, leaf-arc rejections, unresolved:",
          *(stats[k] for k in ("profiles", "minimal_pairs", "degree_survivors",
                               "redundant_leaf_arc", "unresolved")),
          "individual cap sizes:", dict(sorted(hist.items())),
          "first unresolved:", first_unresolved, flush=True)

for name, tree in (
    ("P2", [(0,1)]),
    ("P3", [(0,1),(1,2)]),
    ("P4", [(0,1),(1,2),(2,3)]),
    ("K1,3", [(0,1),(0,2),(0,3)]),
    ("P5", [(0,1),(1,2),(2,3),(3,4)]),
    ("fork5", [(0,1),(0,2),(0,3),(3,4)]),
    ("K1,4", [(0,1),(0,2),(0,3),(0,4)]),
):
    run(name, tree)
```
