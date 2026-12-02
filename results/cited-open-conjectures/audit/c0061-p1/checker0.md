```python
from functools import cache
from itertools import combinations


def is_partition(parts):
    # The finite tuple is implicitly extended by zeros.
    return (all(type(x) is int and x >= 0 for x in parts)
            and all(x >= y for x, y in zip(parts, parts[1:])))


def main():
    n = 12
    lam = tuple(2 * k for k in reversed(range(n)))
    mu = (13,) + (11,) * 10 + (9,)
    switches = 14

    ell = sum(x > 0 for x in lam)
    gaps = tuple(x - y for x, y in zip(lam, lam[1:]))
    partition_ok = is_partition(lam)
    length_gaps_ok = all(g >= 2 for g in gaps[:max(0, ell - 1)])
    sequence_gaps_ok = all(g >= 2 for g in gaps)

    print(f"n={n}, lambda={lam}, entries={len(lam)}, ell(lambda)={ell}, |lambda|={sum(lam)}")
    print(f"partition={partition_ok}, gaps={gaps}")
    print(f"gap condition for i<ell(lambda): {length_gaps_ok}; for i<n: {sequence_gaps_ok}")
    if not (0 < n == len(lam) and partition_ok and length_gaps_ok and sequence_gaps_ok):
        print("VERDICT: DOES-NOT-REFUTE")
        return

    ell_mu = sum(x > 0 for x in mu)
    schur_nonzero = is_partition(mu) and ell_mu <= n
    print(f"mu={mu}, ell(mu)={ell_mu}, |mu|={sum(mu)}, nonzero Schur basis element={schur_nonzero}")
    if not (schur_nonzero and len(mu) == n and sum(mu) == sum(lam)):
        print("The proposed target is not a degree-matched Schur basis index as supplied.")
        print("VERDICT: UNDECIDED")
        return

    # Multiplication by the Vandermonde turns P_lambda(x;-t) into the
    # alternation of x^lambda * prod_{i<j}(x_i + t*x_j). It turns s_mu
    # into the alternant with strictly decreasing exponent vector b.
    # Thus x^b has coefficient +1 there and occurs in no other Schur alternant.
    b = tuple(x + n - 1 - i for i, x in enumerate(mu))
    a = tuple(x + i for i, x in enumerate(lam))  # Choose t*x_j in every pair.
    pairs = n * (n - 1) // 2
    print(f"all-right exponents a={a}, Schur target b={b}")

    @cache
    def tally(used, pending, left):
        i = used.bit_count()
        if i == n:
            return int(left == 0 and not pending), 0

        # pending is the sorted multiset of endpoints not yet processed.
        incoming = pending.count(i)
        tail = pending[incoming:]
        even = odd = 0
        for j, target in enumerate(b):
            bit = 1 << j
            if used & bit:
                continue
            outgoing = target - a[i] + incoming
            if not 0 <= outgoing <= min(left, n - i - 1):
                continue

            flip = (used >> (j + 1)).bit_count() % 2
            for endpoints in combinations(range(i + 1, n), outgoing):
                e, o = tally(used | bit, tuple(sorted(tail + endpoints)), left - outgoing)
                if flip:
                    e, o = o, e
                even += e
                odd += o
        return even, odd

    even, odd = tally(0, (), switches)
    degree = pairs - switches  # Each switch replaces t*x_j by x_i.
    coefficient = even - odd
    print(f"pairs={pairs}, switches={switches}, even={even}, odd={odd}")
    print(f"[t^{degree}] of the s_mu coefficient in P_lambda(x;-t) = {coefficient}")
    if coefficient < 0:
        print("VERDICT: REFUTES")
    else:
        print("The tested coefficient is nonnegative; this alone does not establish Schur positivity.")
        print("VERDICT: UNDECIDED")


if __name__ == "__main__":
    main()
```
