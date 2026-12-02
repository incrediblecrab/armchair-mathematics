```python
from collections import Counter
from itertools import combinations, pairwise
from math import comb


def is_partition(parts):
    # A finite tuple represents a sequence continued by zeros.
    return (all(type(x) is int and x >= 0 for x in parts)
            and all(a >= b for a, b in pairwise(parts)))


def main():
    n = 6
    lam = (10, 8, 6, 4, 2, 0)
    mu = (6, 6, 6, 4, 4, 4)
    ell = sum(x > 0 for x in lam)
    gaps = tuple(a - b for a, b in pairwise(lam))

    hypotheses = {
        "sequence has n entries": len(lam) == n,
        "lambda is a partition": is_partition(lam),
        "gaps through partition length are >= 2": all(
            g >= 2 for g in gaps[:max(0, ell - 1)]
        ),
        "all n-variable sequence gaps are >= 2": all(g >= 2 for g in gaps),
    }
    print(f"n={n}, lambda={lam}, length={ell}, size={sum(lam)}, gaps={gaps}")
    print("hypotheses:", hypotheses)
    if not all(hypotheses.values()):
        print("VERDICT: DOES-NOT-REFUTE")
        return

    mu_length = sum(x > 0 for x in mu)
    print(f"mu={mu}, length={mu_length}, size={sum(mu)}, "
          f"partition={is_partition(mu)}, survives in {n} variables={mu_length <= n}")

    pairs = tuple(combinations(range(n), 2))
    m = len(pairs)
    delta = tuple(reversed(range(n)))
    target = tuple(x + d for x, d in zip(mu, delta, strict=True))
    base = tuple(x + i for i, x in enumerate(lam))
    print(f"base={base}, target=mu+delta={target}, pairs={m}")

    # Multiplication by the Vandermonde turns the quoted symmetrization
    # at -t into the alternation of x^lambda * prod_{i<j}(x_i + t*x_j).
    # Choosing t*x_j everywhere gives exponent base. Switching to x_i
    # on S gives the stated b and leaves t-degree m-|S|.
    coeff = Counter()
    four_hits = Counter()
    for k in range(m + 1):
        for subset in combinations(pairs, k):
            b = list(base)
            for i, j in subset:
                b[i] += 1
                b[j] -= 1
            if len(set(b)) != n:
                continue  # Equal exponents cancel under alternation.

            desc = tuple(sorted(b, reverse=True))
            sign = (-1) ** (sum(b[i] < b[j] for i, j in pairs) % 2)
            # The sorted alternant divided by the Vandermonde is s_nu
            # by the n-variable Schur alternant formula.
            nu = tuple(x - d for x, d in zip(desc, delta))
            coeff[nu, m - k] += sign
            if k == 4 and desc == target:
                four_hits[sign] += 1

    degree = m - 4
    claimed = coeff[mu, degree]
    assert claimed == four_hits[1] - four_hits[-1]
    print(f"four-element subsets={comb(m, 4)}, matching sign +1={four_hits[1]}, "
          f"matching sign -1={four_hits[-1]}, signed sum={claimed}")
    print("coefficient of s_mu (t-degree: nonzero coefficient):",
          {j: coeff[mu, j] for j in range(m + 1) if coeff[mu, j]})

    # All subsets were included, so unrecorded Schur/t coefficients are zero.
    negative = [(nu, j, c) for (nu, j), c in coeff.items() if c < 0]
    print("number of negative Schur/t coefficients:", len(negative))
    if negative:
        nu, j, c = (mu, degree, claimed) if claimed < 0 else negative[0]
        print(f"witness: coefficient of t^{j} * s_{nu} is {c}")
    print("VERDICT: REFUTES" if negative else "VERDICT: DOES-NOT-REFUTE")


if __name__ == "__main__":
    main()
```
