```python
from collections import Counter
from functools import cache
from itertools import permutations, product

def chains(outer, weights):
    if not weights:
        if not any(outer):
            yield ()
        return
    target = sum(outer) - weights[-1]
    # Interlacing is equivalent to removing a horizontal strip.
    bounds = [range(lo, hi + 1) for lo, hi in zip(outer[1:] + (0,), outer)]
    for inner in product(*bounds):
        if sum(inner) != target or sum(x > 0 for x in inner) > len(weights) - 1:
            continue
        for path in chains(inner, weights[:-1]):
            yield path + ((outer, inner),)

def cells(shape):
    for i, row in enumerate(shape):
        for j in range(1, row + 1):
            yield i, j, row - j, sum(x >= j for x in shape[i + 1:])

@cache
def strip(outer, inner, k):
    # Exponent multiplicities of (1-q^e) in Bhattacharya (22), t=q^k.
    v = Counter()
    for i, j, a, l in cells(inner):
        if outer[i] == inner[i]:
            continue
        L = sum(x >= j for x in outer[i + 1:])
        if L != l:
            continue
        A = outer[i] - j
        v[a + k*(l + 1)] += 1
        v[A + 1 + k*L] += 1
        v[a + 1 + k*l] -= 1
        v[A + k*(L + 1)] -= 1
    return v

def polynomial(terms):
    # Add rational products over a common denominator and divide exactly in Z[q].
    keys = sorted(set().union(*(v.keys() for v in terms)))
    den = {e: max(0, -min(v[e] for v in terms)) for e in keys}
    total = []
    for v in terms:
        f = [1]
        for e in keys:
            for _ in range(v[e] + den[e]):
                g = f + [0]*e
                for i, x in enumerate(f):
                    g[i + e] -= x
                f = g
        total.extend([0] * (len(f) - len(total)))
        for i, x in enumerate(f):
            total[i] += x
    for e in keys:
        for _ in range(den[e]):
            for i in range(e, len(total)):
                total[i] += total[i - e]
            assert len(total) > e and not any(total[-e:]), ("inexact division", e)
            del total[-e:]
    return total

signs = (1, -1, -1, -1, 1)
half_counts = Counter()
full_counts = Counter()
print("r k D support first_four_nonzero_degrees_and_coefficients "
      "half_positive half_zero half_negative increasing_to_midpoint")
for r in range(3, 9):
    mu = (3*r + 2, 2*r + 1, r + 1)
    lam = (3*r + 1, 2*r + 1, r + 1, 1)
    shifts = ((0,0,0,0), (1,-1,0,0), (0,1,-1,0), (0,0,1,-1), (1,-1,1,-1))
    weights = [tuple(x+y for x,y in zip(lam,h)) for h in shifts]

    # Verify from the full four-variable Schur alternant that no term was missed.
    delta = (3,2,1,0)
    surviving = Counter()
    for p in permutations(delta):
        g = tuple(x+y-z for x,y,z in zip(lam,delta,p))
        if min(g) < 0:
            continue
        g = tuple(sorted(g, reverse=True))
        if all(sum(g[:j]) <= sum(mu[:j]) for j in range(1,5)):
            inv = sum(p[i] < p[j] for i in range(4) for j in range(i+1,4))
            surviving[g] += (-1)**inv
    assert surviving == Counter(dict(zip(weights, signs)))
    paths = [list(chains(mu, w)) for w in weights]
    assert [len(ps) for ps in paths] == [4,2,1,2,1]

    for k in (r-1, r, r+1):
        cell_exps = [a + k*(l+1) for _,_,a,l in cells(mu)]
        D = sum(e-1 for e in cell_exps)
        base = Counter(cell_exps)
        base[1] -= sum(mu)  # Equation (1.1), divided by (1-q)^|mu|.
        M = []
        for ps in paths:
            terms = []
            for path in ps:
                v = base.copy()
                for outer, inner in path:
                    v.update(strip(outer, inner, k))
                terms.append(v)
            f = polynomial(terms)
            assert len(f) == D+1 and f == f[::-1] and f[0] == len(ps)
            M.append(f)

        N = [sum(s*x for s,x in zip(signs, col)) for col in zip(*M)]
        assert N[0] == 0 and N == N[::-1]
        nz = [(d,x) for d,x in enumerate(N) if x]
        half = N[:D//2+1]
        h = Counter((x>0)-(x<0) for x in half)
        half_counts.update(h)
        full_counts.update((x>0)-(x<0) for x in N)
        print(r, k, D, (nz[0][0], nz[-1][0]) if nz else None, nz[:4],
              h[1], h[0], h[-1], all(a<=b for a,b in zip(half,half[1:])))
        if h[-1]:
            d = next(i for i,x in enumerate(half) if x<0)
            print("NEGATIVE CERTIFICATE", mu, lam, k, d, [f[d] for f in M], N[d])
        if (r,k) in ((3,2),(8,9)):
            print("midpoint certificate", r, k, D//2, [f[D//2] for f in M], N[D//2])
print("Totals (positive, zero, negative): midpoint-inclusive",
      tuple(half_counts[s] for s in (1,0,-1)), "full",
      tuple(full_counts[s] for s in (1,0,-1)))
```
