```python
from itertools import combinations
from math import comb

edges = list(combinations(range(4), 2))

def graphic(mask):
    parts = [{i} for i in range(4)]
    for i, (a, b) in enumerate(edges):
        if mask & (1 << i):
            u = next(p for p in parts if a in p)
            v = next(p for p in parts if b in p)
            if u != v:
                parts.remove(v)
                u.update(v)
    closure = sum(1 << i for i, (a, b) in enumerate(edges)
                  if any(a in p and b in p for p in parts))
    return 4 - len(parts), closure

gr, gc = zip(*(graphic(m) for m in range(64)))

def gamma(p):
    g = []
    for i in range(4):
        g.append(p[i] - sum(g[j]*comb(6-2*j, i-j) for j in range(i)))
    assert all(p[i] == sum(g[j]*comb(6-2*j, i-j)
                           for j in range(4) if j <= i <= 6-j)
               for i in range(7))
    return tuple(g)

def run(k):
    E = (1 << (6+k)) - 1
    r = [gr[m & 63] + (m >> 6).bit_count() for m in range(E+1)]
    flats = sorted((m for m in range(E) if gc[m & 63] == (m & 63)),
                   key=lambda m: (r[m], m))
    low = [f for f in flats if r[f] <= 5]
    small = [f for f in flats if r[f] == 6]
    large = [f for f in flats if r[f] > 6]

    # Independent check of the flag calculation, using Props. 4.6 and 4.7.
    # For F* use 1+...+x^d; for H* the x^d term cancels.
    F = {0: [1]}
    def lower_sum(h, rank, augmented):
        p = [0] * (rank + int(augmented))
        for f, v in F.items():
            if f & ~h:
                continue
            d = rank - r[f]
            assert d > 0
            sign = 1 if d % 2 else -1
            for i, a in enumerate(v):
                for j in range(d + int(augmented)):
                    p[i+j] += sign*a
        return p

    for f in low[1:]:
        F[f] = lower_sum(f, r[f], True)
    fixed = lower_sum(E, 7, False)
    weight = {h: lower_sum(h, 6, True) for h in small + large}
    base = gamma([a + sum(weight[f][j] for f in small)
                  for j, a in enumerate(fixed)])
    delta = [gamma([a - sum(weight[f][j] for f in small if not f & ~h)
                    for j, a in enumerate(weight[h])]) for h in large]
    assert base == {5: (35,2635,12862,3972), 6: (121,8754,41261,12367)}[k]

    # Each recursion node is a labelled erection: retain all uncovered
    # rank-six flats, and add exactly the larger flats selected on the path.
    compat = [sum(1 << j for j, v in enumerate(large) if r[h & v] < 6)
              for h in large]
    counts, witness = {}, {}
    def visit(todo, selected, g):
        if g not in counts:
            counts[g] = 0
            witness[g] = selected
        counts[g] += 1
        a,b,c,d = g
        while todo:
            bit = todo & -todo
            todo ^= bit
            i = bit.bit_length()-1
            u,v,w,z = delta[i]
            visit(todo & compat[i], selected | bit, (a+u,b+v,c+w,d+z))
    visit((1 << len(large))-1, 0, base)

    def disc(a,b,c,d):
        return b*b*c*c - 4*a*c**3 - 4*d*b**3 - 27*a*a*d*d + 18*a*b*c*d
    print("k", k, "labelled erections", sum(counts.values()), "distinct G", len(counts))
    for label, fn, choose in [
        ("max 2197G(-1/13)", lambda a,b,c,d: 2197*a-169*b+13*c-d, max),
        ("min 8G(-1/2)", lambda a,b,c,d: 8*a-4*b+2*c-d, min),
        ("min constant", lambda a,b,c,d: a, min),
        ("min cubic coefficient", lambda a,b,c,d: d, min),
        ("min discriminant", disc, min),
    ]:
        val = choose(fn(*g) for g in counts)
        opt = [g for g in counts if fn(*g) == val]
        g = min(opt)
        chosen = [h for i,h in enumerate(large) if witness[g] & (1 << i)]
        assert all(r[h & v] < 6 for h,v in combinations(chosen, 2))
        hyperplanes = chosen + [f for f in small if not any((f & ~h) == 0 for h in chosen)]
        assert all(sum((f & ~h) == 0 for h in hyperplanes) == 1 for f in small)
        assert gamma([a + sum(weight[h][j] for h in hyperplanes)
                      for j,a in enumerate(fixed)]) == g
        print(label, val, "attaining covers", sum(counts[p] for p in opt),
              "one G", g, "larger hyperplane masks", chosen)

for k in (5, 6):
    run(k)
```
