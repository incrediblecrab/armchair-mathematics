```python
import numpy as np
from itertools import groupby
from math import comb, factorial, prod

# Normalize an affine basis to 0,e_1,...,e_h. Every remaining label is
# unrestricted: it may repeat a basis label or another remaining label.
def packet_test(h):
    n, k = 3**h, 2*h
    pw = 3**np.arange(h, dtype=np.int32)
    pts = (np.arange(n)[:, None] // pw) % 3
    bary = np.column_stack(((1 - pts.sum(axis=1)) % 3, pts))
    sub = (((pts[None, :, :] - pts[:, None, :]) % 3) @ pw).astype(np.intp)
    twice = ((2*pts % 3) @ pw).astype(np.intp)
    basis = (0,) + tuple(map(int, pw))

    # d[j,t] counts indexed j-packet subsets. Each label supplies two packets.
    def add(d, v):
        e = d.copy()
        e[1:] += 2*d[:-1, sub[v]]
        e[2:] += d[:-2, sub[twice[v]]]
        return e

    d = np.zeros((k+1, n), dtype=np.int32)
    d[0, 0] = 1
    for v in basis:
        d = add(d, v)
    if h == 1:
        assert d[k].sum() == comb(4, 2)
        print("h=1 indexed counts:", d[k].tolist())
        return

    prefixes = templates = repeated = misses = 0
    first_miss = None

    def visit(d, prefix, tied):
        nonlocal prefixes, templates, repeated, misses, first_miss
        if len(prefix) < h-2:
            # Permuting barycentric rows permutes the affine basis. Sort rows
            # lexicographically on the prefix, keeping all stabilizer ties.
            ok = np.all(~tied | (bary[:, :-1] <= bary[:, 1:]), axis=1)
            for v in np.flatnonzero(ok):
                visit(add(d, v), prefix+(int(v),),
                      tied & (bary[v, :-1] == bary[v, 1:]))
            return

        rows = [tuple(bary[v, i] for v in prefix) for i in range(h+1)]
        orbit = factorial(h+1) // prod(factorial(len(list(g))) for _, g in groupby(rows))
        prefixes += 1
        templates += orbit*n
        used = set(basis+prefix)
        repeated += orbit*(n if len(used) < len(basis+prefix) else len(used))

        # For last label v and target t the exact coefficient is
        # d[k,t] + 2*d[k-1,t-v] + d[k-2,t-2v]. Only test potential zeros.
        holes = np.flatnonzero(d[k] == 0)
        if len(holes):
            bad = ((d[k-1, sub[:, holes]] == 0) &
                   (d[k-2, sub[twice[:, None], holes]] == 0))
            misses += orbit*int(np.count_nonzero(bad))
            if bad.any() and first_miss is None:
                v, j = np.argwhere(bad)[0]
                first_miss = (basis+prefix+(int(v),), int(holes[j]))

    visit(d, (), np.ones(h, dtype=bool))
    assert templates == n**(h-1)
    assert repeated == templates - prod(n-(h+1)-i for i in range(h-1))
    print("h", h, "canonical prefixes", prefixes, "ordered templates", templates,
          "with repeats", repeated, "missing (template,target) pairs", misses,
          "first miss", first_miss, flush=True)

print("h=0: one empty selection, one target")
for h in range(1, 6):
    packet_test(h)

for h in range(6):
    reserve, pad = 4*h, 14-2*h
    left = 85 - 3*(reserve+pad)
    D = 1 + 2*(h+1) + 8*(5-h)
    assert left == D
    Ls = list(range(3, left+1, 3))
    pads = [(45-6*h-L)//3 for L in Ls]
    assert all(0 <= p <= pad and L+3*p+6*h == 45 for p,L in zip(pads,Ls))
    print("h", h, "required triples", reserve+pad, "tagged D", D,
          "forced length range", (min(Ls), max(Ls)), "padding range", (min(pads), max(pads)))
```
