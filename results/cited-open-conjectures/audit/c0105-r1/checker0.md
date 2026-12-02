```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def check(ok, reason):
    if not ok:
        print("Reason:", reason)
        print("VERDICT: UNDECIDED")
        raise SystemExit


def embeddings(w, x, k):
    # After i symbols of x, d[j] counts ways to match w[:i-j] with j deletions.
    d = [1] + [0] * k
    for i, bit in enumerate(x):
        for j in range(k, -1, -1):
            t = i - j
            keep = d[j] if 0 <= t < len(w) and w[t] == bit else 0
            d[j] = keep + (d[j - 1] if j else 0)
    return d[k]


def audit(label, w, n, k, Z, pair_probability):
    N = n + k
    counts = Counter()
    fillings = tuple(product("01", repeat=k))
    for D in combinations(range(N), k):
        x = list(w)
        for i in D:
            x.insert(i, "?")
        for b in fillings:
            for i, bit in zip(D, b):
                x[i] = bit
            counts["".join(x)] += 1

    # Conversely, any embedding gives one enumerated pair: its omitted
    # positions D and the bits of x at D. Thus unlisted words have e=0.
    check(all(len(x) == N and set(x) <= {"0", "1"} and
              embeddings(w, x, k) == count for x, count in counts.items()),
          f"{label}: invalid transmitted word or embedding count")

    hist = sorted(Counter(counts.values()).items())
    mass = sum(e * frequency for e, frequency in hist)
    check(mass == Z, f"{label}: embedding mass {mass} differs from Z={Z}")
    evidence = mass * pair_probability
    check(evidence == Fraction(1, 2**n), f"{label}: incorrect received-word probability")
    check(all(e * pair_probability / evidence == Fraction(e, Z) for e, _ in hist),
          f"{label}: posterior differs from e/Z")

    # f(0)=f(1)=0; the remaining terms give Phi=log2(Q).
    powers = [(e, e * frequency) for e, frequency in hist if e > 1]
    Q = prod(base**exponent for base, exponent in powers)
    expression = " * ".join(f"{base}^{exponent}" for base, exponent in powers) or "1"
    print(f"{label} = {w}")
    print(f"  #x with e=0: {2**N - len(counts)}; positive e -> #x: {dict(hist)}")
    print(f"  sum e = {mass}; P(receive {label}) = {evidence}")
    print(f"  Q({label}) = {expression}")
    print(f"  Phi({label}) = log2(Q({label})); H({label}) = log2({Z}) - Phi({label})/{Z}")
    return Q


def relation(x, y):
    return "<" if x < y else ">" if x > y else "="


def main():
    n, k = 64, 3
    N = n + k
    y = "01" * 16 + "10" * 16
    a = "01" * 32
    z = "0" * n

    print(f"Deletion channel: received length {n}, deletions {k}, transmitted length {N}")
    valid = (0 <= k <= N and
             all(len(w) == n and set(w) <= {"0", "1"} for w in (y, a, z)) and
             a == "".join(str(i % 2) for i in range(n)) and set(z) == {"0"})
    print(f"Binary words, lengths, alternating and constant references valid: {valid}")
    if not valid:
        print("VERDICT: DOES-NOT-REFUTE")
        return

    sets = comb(N, k)
    prior = Fraction(1, 2**N)
    per_set = Fraction(1, sets)
    check(2**N * prior == 1 and sets * per_set == 1, "channel laws are not normalized")
    Z = 2**k * sets
    print(f"Uniform P(X=x) = {prior}; uniform P(D|X=x) = {per_set}; Z_D = {Z}")

    qy, qa, qz = (audit(label, w, n, k, Z, prior * per_set)
                  for label, w in (("y", y), ("A", a), ("z", z)))
    # Common positive Z makes entropy strictly decreasing in Q.
    for label, q in (("A", qa), ("z", qz)):
        print(f"Q(y) {relation(qy, q)} Q({label}); H(y) {relation(q, qy)} H({label})")
    print("VERDICT: REFUTES" if qy < qa or qy > qz else "VERDICT: DOES-NOT-REFUTE")


if __name__ == "__main__":
    main()
```
