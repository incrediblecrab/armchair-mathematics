```python
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import prod

I = (0, 1, 4, 10)
perms = [(p, sum(p[i] > p[j] for i, j in combinations(range(4), 2)) % 2)
         for p in permutations(range(4))]
splits = []
for p, q in combinations(range(4), 2):
    r, s = sorted(set(range(4)) - {p, q})
    splits.append((p, q, r, s, (-1)**(p + q - 1)))

# The five entries are [u^j] C_n(1+u), i.e. derivatives divided by j!.
def jet(n):
    v = [1, 0, 0, 0, 0]
    m = n + 1
    for h in range(1, m):
        for j in range(4, 0, -1):
            v[j] = m*v[j] + (m-h)*v[j-1]
        v[0] *= m
    return v

jets = [jet(n) for n in range(51)]

@cache
def pair(n, m):
    return tuple(sum(jets[n][i]*jets[m][j-i] for i in range(j+1))
                 for j in range(5))

for D in (84, 104):
    w = [k*(D-k)*(2*k-D)**2 for k in range(D+1)]
    # Newton expansion w(k) = sum_j delta^j w(0) binom(k,j).
    diff, weights = w[:5], []
    while diff:
        weights.append(diff[0])
        diff = [b-a for a, b in zip(diff, diff[1:])]

    @cache
    def weighted_pair(n, m):
        v = pair(n, m)
        return tuple(sum(weights[i+j]*v[j] for j in range(5-i))
                     for i in range(5))

    ranked = []
    for J in combinations(range(41), 4):
        if sum(I) + sum(J) != D:
            continue
        scores = [0, 0]
        for (p, q, r, s), parity in perms:
            top = pair(I[0]+J[p], I[1]+J[q])
            bot = weighted_pair(I[2]+J[r], I[3]+J[s])
            scores[parity] += sum(a*b for a, b in zip(top, bot))
        E, O = scores
        assert O > 0
        ranked.append((Fraction(E, O), J, E, O))
    ranked.sort()
    ratio, best, E, O = ranked[0]
    print("D, screened, E<O, E=O:", D, len(ranked),
          sum(e < o for _, _, e, o in ranked), sum(e == o for _, _, e, o in ranked))
    print("minimum E/O: J =", best, "ratio =", ratio, "E-O =", E-O)
    if E > O:
        print("floor(O/(E-O)) at minimum:", O//(E-O))

    # Expand in ranked order, including the remaining minors after the first 24.
    # Every signed coefficient has absolute value <= 24*51^D, since each
    # permutation product has nonnegative coefficients and Q(1) <= 51^D.
    width = ((48*51**D).bit_length() + 7)//8
    B = 1 << (8*width)
    bias = (B//2)*sum(B**k for k in range(D+1))
    C = [prod(h + (n+1-h)*B for h in range(1, n+1)) for n in range(51)]

    def two_rows(i, j):
        return {(p, q): C[i+p]*C[j+q] - C[i+q]*C[j+p]
                for p, q in combinations(range(41), 2)}

    upper, lower = two_rows(*I[:2]), two_rows(*I[2:])
    positive = zero = negative = increasing = 0
    first_negative = None
    shoulder = max(range(1, D//2), key=w.__getitem__)

    for position, (_, J, E, O) in enumerate(ranked, 1):
        z = sum(sign*upper[J[p], J[q]]*lower[J[r], J[s]]
                for p, q, r, s, sign in splits)
        # The bias gives one unsigned base-B digit per signed coefficient,
        # without borrowing or carrying even if a coefficient is negative.
        raw = (bias + z).to_bytes(width*(D+1), 'little')
        c = [int.from_bytes(raw[i:i+width], 'little') - B//2
             for i in range(0, len(raw), width)]
        assert c == c[::-1] and sum(x*y for x, y in zip(c, w)) == E-O
        positive += sum(x > 0 for x in c)
        zero += c.count(0)
        negative += sum(x < 0 for x in c)
        increasing += all(c[k-1] < c[k] for k in range(1, D//2+1))
        if first_negative is None and min(c) < 0:
            k = next(k for k, x in enumerate(c) if x < 0)
            first_negative = (I, J, k, c[k])
            print("COUNTEREXAMPLE (I,J,k,c_k):", first_negative)
        if position == 1:
            print("minimum-ratio minor at maximum lower-shoulder weight:",
                  "k =", shoulder, "c_k =", c[shoulder])
        if position in (24, len(ranked)):
            print("expanded, positive/zero/negative coefficients, strictly increasing to midpoint:",
                  position, (positive, zero, negative), increasing, flush=True)
```
