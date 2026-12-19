```python
from collections import defaultdict

def mask(points):
    return sum(1 << x for x in points)

def affine_key(D, n):
    return min(mask((a*x+b) % n for x in D)
               for a in range(1, n) for b in range(n))

def search(D, n):
    blocks = [mask((x+t) % n for x in D) for t in range(n)]
    assert len(set(blocks)) == n
    cover = defaultdict(int)
    for t, block in enumerate(blocks):
        h = block
        while True:
            cover[h] |= 1 << t
            if h == 0:
                break
            h = (h-1) & block

    holes = [h for h, c in cover.items() if c.bit_count() >= 2]
    V = sorted(holes, key=lambda h: (-sum(bool(cover[h] & cover[g])
                                           for g in holes), h))
    adj = [sum(1 << j for j, g in enumerate(V)
               if i != j and cover[h] & cover[g]) for i, h in enumerate(V)]
    target = (1 << len(D)) + 1
    best = [i for i, h in enumerate(V) if h & ~blocks[0] == 0]
    nodes = 0

    def color_order(P):
        order, bounds = [], []
        color = 0
        while P:
            color += 1
            Q = P
            while Q:
                bit = Q & -Q
                v = bit.bit_length()-1
                order.append(v)
                bounds.append(color)
                P ^= bit
                Q &= ~(bit | adj[v])
        return order, bounds

    def expand(P, path):
        nonlocal best, nodes
        nodes += 1
        if len(path) > len(best):
            best = path.copy()
        if len(best) >= target or len(path) + P.bit_count() <= len(best):
            return
        order, bounds = color_order(P)
        for v, bound in zip(reversed(order), reversed(bounds)):
            # The remaining prefix has a proper coloring with 'bound' colors.
            if len(path) + bound <= len(best):
                return
            expand(P & adj[v], path + [v])
            if len(best) >= target:
                return
            P ^= 1 << v

    P = (1 << len(V))-1
    root_colors = color_order(P)[1][-1]
    expand(P, [])
    full = (1 << n)-1
    S = [full ^ V[i] for i in best]
    Bshifts = [full ^ block for block in blocks]
    rows = []
    for i, s in enumerate(S):
        row = ""
        for u in S[i:]:
            common = s & u
            t = next(t for t, b in enumerate(Bshifts) if b & ~common == 0)
            row += format(t, "x")
        rows.append(row)
    assert len(S) == len(set(S))
    return len(V), root_colors, nodes, len(best), (S, rows) if len(S) >= target else None

for n, seed in [(11, (1,3,4,5,9)), (13, (1,3,4,9,10,12))]:
    d = set(seed)
    cases = {seed} | {tuple(sorted((d-{x}) | {y}))
                      for x in d for y in set(range(n))-d}
    assert len(cases) == 1 + len(d)*(n-len(d))
    groups = defaultdict(list)
    for D in sorted(cases):
        groups[affine_key(D, n)].append(D)
    print(f"n={n} cases={len(cases)} affine_classes={len(groups)}", flush=True)
    for members in groups.values():
        D = seed if seed in members else members[0]
        vertices, colors, nodes, size, cert = search(D, n)
        print(f"D={D} cases={len(members)} vertices={vertices} "
              f"root_colors={colors} nodes={nodes} "
              f"{'target_clique' if cert else 'exact_reduced_max'}={size}", flush=True)
        if cert:
            print("B =", sorted(set(range(n))-set(D)))
            print("S masks (bit x denotes residue x) =", cert[0])
            print("shift rows (hex digit j-i certifies pair i,j) =", cert[1], flush=True)
```
