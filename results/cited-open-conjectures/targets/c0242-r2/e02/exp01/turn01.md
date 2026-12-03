```python
from collections import defaultdict
from math import comb, isqrt

P = (1 << 61) - 1

def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))

def half_sums(cells):
    sums = [(0, 0)]
    for A, E in cells:
        A, E = A % P, E % P
        sums += [((x + A) % P, (y + E) % P) for x, y in sums]
    return sums  # index is the subset mask

def search(t):
    n = 4*t*t
    N = n - 1
    a = 2*t*t - t - 1
    bounds = []
    for u in range(8):
        b = a - u*t
        bounds.extend([(b, b), (b+1, b+1), (b+2, b+2), (b+3, b+t-1)])

    lo, hi = a - 7*t, a + t - 1
    assert 2*hi < N and sum(r-l+1 for l, r in bounds) == hi-lo+1
    C, D = comb(N, lo), comb(n, lo)
    atoms = {}
    for k in range(lo, hi+1):
        Dnext = D*(n-k)//(k+1)
        s = (-1)**k
        # The reflected weight N-k contributes s*C(n,k+1) to E.
        atoms[k] = (s*C*(N-2*k), s*(Dnext-D))
        C, D = C*(N-k)//(k+1), Dnext
    cells = [tuple(sum(atoms[k][j] for k in range(l, r+1)) for j in (0, 1))
             for l, r in bounds]

    seed = (a, a+1, N-a-1, N-a)
    W = [(-1)**k * comb(N, k) for k in seed]
    centered = [sum(w*(N-2*k)**j for w, k in zip(W, seed)) for j in range(4)]
    assert centered == [0, 0, 0, 16*t*(2*t+1)*W[0]]
    assert cells[0][0] == -cells[1][0] != 0
    seed_E = cells[0][1] + cells[1][1]
    assert seed_E == sum((-1)**(N-k)*comb(n, k) for k in seed)
    assert seed_E*(a+1)*(n-a)*(a+2)*(n-a-1) == W[0]*(2*t+1)*n*2*t

    left = defaultdict(list)
    for mask, (A, E) in enumerate(half_sums(cells[:16])):
        left[A].append((E, mask))  # retain every collision
    mod_A = exact_A = 0
    mod_hits, exact_hits = [0, 0], [0, 0]
    examples = []
    seed_seen = False
    for rm, (ra, re) in enumerate(half_sums(cells[16:])):
        for le, lm in left.get((-ra) % P, ()):
            mask = lm | (rm << 16)
            if not mask:
                continue
            mod_A += 1
            er = (le + re) % P
            if er in (0, 1):
                mod_hits[er] += 1
            selected = [i for i in range(32) if mask & (1 << i)]
            A = sum(cells[i][0] for i in selected)
            E = sum(cells[i][1] for i in selected)
            assert A % P == 0 and E % P == er
            if A != 0:
                continue
            exact_A += 1
            seed_seen |= mask == 3
            if len(examples) < 12:
                examples.append((hex(mask), er))
            if er not in (0, 1) or E != er:
                continue
            exact_hits[E] += 1
            low = {k for i in selected for k in range(bounds[i][0], bounds[i][1]+1)}
            support = low | {N-k for k in low} | ({n} if E else set())
            weights = [(k, (-1)**k * comb(n, k)) for k in sorted(support)]
            moments = [sum(w*k**j for k, w in weights) for j in range(4)]
            assert 0 < len(support) < n+1 and moments == [0]*4
            print("COUNTEREXAMPLE:", "t", t, "n", n, "selected lower cells",
                  [bounds[i] for i in selected], "reflect about N/2 with N", N,
                  "append", E, "raw moments", moments, flush=True)
    assert seed_seen
    print(t, mod_A, exact_A, *mod_hits, *exact_hits, examples, flush=True)
    return (mod_A, exact_A, *mod_hits, *exact_hits)

skipped = [t for t in range(61, 81) if prime(4*t*t+1)]
tested = [t for t in range(61, 81) if t not in skipped]
print("Skipped t (n+1 prime):", skipped)
print("All counts exclude the empty mask. Columns: t, modular A=0, exact A=0,"
      " modular pair hits E=0,1, exact pair hits E=0,1,"
      " first exact A=0 masks with E mod P")
rows = [search(t) for t in tested]
print("TOTALS:", tuple(map(sum, zip(*rows))), "tested sizes:", len(tested),
      "nonempty selections covered:", len(tested)*((1 << 32)-1))
```
