```python
from random import Random

def bits(x):
    while x:
        a = x & -x
        yield a.bit_length() - 1
        x ^= a

def reduce_by(x, piv):
    for k in range(len(piv) - 1, -1, -1):
        if (x >> k) & 1:
            x ^= piv[k]
    return x

def insert(x, piv):
    x = reduce_by(x, piv)
    if not x:
        return False
    piv[x.bit_length() - 1] = x
    return True

def rank_on(cols, mask, d):
    piv = [0] * d
    return sum(insert(cols[j], piv) for j in bits(mask))

def shifts(n, B):
    full = (1 << n) - 1
    return [((B << t) & full) | (B >> (n-t)) for t in range(n)]

def dual_columns(cols, b):
    # A dependency ending at each nonpivot column gives a kernel basis.
    piv = [0] * b
    support = [0] * b
    dependencies = []
    for j, v in enumerate(cols):
        s = 1 << j
        while v:
            k = v.bit_length() - 1
            if not piv[k]:
                piv[k], support[k] = v, s
                break
            v ^= piv[k]
            s ^= support[k]
        else:
            assert s
            dependencies.append(s)
    assert len(dependencies) == len(cols) - b
    return [sum(((s >> j) & 1) << i for i, s in enumerate(dependencies))
            for j in range(len(cols))]

def grouped_trial(n, B, g, trial):
    # First reserve m dimensions per full residue class. Once these
    # subspaces are fixed, only the one or two extra positions of a
    # translate have to be made independent modulo its full classes.
    rng = Random((B << 16) + trial)
    b, m = B.bit_count(), n // g
    fibres = [sum(1 << j for j in range(r, n, g)) for r in range(g)]
    generators, spaces = [], []
    for r in range(g):
        piv = [0] * b
        gen = []
        while len(gen) < m:
            v = rng.randrange(1, 1 << b)
            if insert(v, piv):
                gen.append(v)
        space = [0]
        for v in gen:
            space += [x ^ v for x in space]
        generators.append(gen)
        spaces.append(space[1:])

    masks = shifts(n, B)
    quotient_pivs = []
    extra_incidence = [[] for _ in range(n)]
    for t, mask in enumerate(masks):
        piv = [0] * b
        extras = mask
        for r, f in enumerate(fibres):
            if (mask & f) == f:
                extras ^= f
                for v in generators[r]:
                    if not insert(v, piv):
                        return None
        assert extras.bit_count() in (1, 2)
        quotient_pivs.append(piv)
        for j in bits(extras):
            extra_incidence[j].append(t)

    order = list(range(n))
    rng.shuffle(order)
    chosen = [[0] * b for _ in range(g)]
    cols = [0] * n
    for j in order:
        r = j % g
        candidates = spaces[r].copy()
        rng.shuffle(candidates)
        constraints = [chosen[r]] + [quotient_pivs[t] for t in extra_incidence[j]]
        for v in candidates:
            if all(reduce_by(v, p) for p in constraints):
                for p in constraints:
                    assert insert(v, p)
                cols[j] = v
                break
        else:
            return None
    return cols

for n, B, g in [(25, 0x318c67, 5), (27, 0x124924b, 3), (27, 0x124924f, 3)]:
    full = (1 << n) - 1
    masks = shifts(n, B)
    b = B.bit_count()
    for trial in range(5000):
        cols = grouped_trial(n, B, g, trial)
        if cols is None:
            continue
        dual = dual_columns(cols, b)
        primal_ranks = [rank_on(cols, mask, b) for mask in masks]
        dual_ranks = [rank_on(dual, full ^ mask, n-b) for mask in masks]
        assert primal_ranks == [b] * n and dual_ranks == [n-b] * n
        print("n", n, "B", hex(B), list(bits(B)), "trial", trial,
              "verified translate ranks", (b, n-b), "counts", (n, n),
              "primal and complementary star sizes", (1 << (n-b), 1 << b))
        print("primal columns, positions 0 through n-1:", cols, flush=True)
        break
    else:
        print("UNRESOLVED after 5000 trials:", n, hex(B), flush=True)
```
