```python
import json
from math import gcd


def admits_map(k):
    if type(k) is not int or k < 1:
        raise ValueError("k must be a positive integer")

    largest = [0] * (k + 1)
    primes = []
    for p in range(2, k + 1):
        if largest[p] == 0:
            primes.append(p)
            for n in range(p, k + 1, p):
                largest[n] = p

    if any(k % (p * p) == 0 for p in primes):
        raise ValueError("This checker requires squarefree group order")
    # By Cauchy's theorem there is an element of each prime order dividing k.
    # They commute, so their product has order k. Thus Z/kZ suffices.

    # f(1)=0, and f(n) is the sum of its prime labels with multiplicity.
    # Conversely every such labeling satisfies the product identities.
    # Surjectivity between two k-element sets is equivalent to injectivity.
    search_primes = [p for p in primes if p * p <= k or k // p >= 3]
    pairs = [p for p in primes if p * p > k and k // p == 2]
    singles = [p for p in primes if k // p == 1]

    stages = []
    for i, p in enumerate(search_primes):
        # The newly determined integers are exactly p**e * m with largest[m] < p.
        layers, updates = [], []
        power, e = p, 1
        while power <= k:
            ms = [m for m in range(1, k // power + 1) if largest[m] < p]
            layers.append(ms)
            # Only these individual values can be cofactors at a later stage.
            updates.extend((power * m, e, m) for m in ms
                           if power * m <= k // (p + 1))
            power *= p
            e += 1

        # For every still-unassigned s <= k//m, all s*t with t in the
        # first-layer prefix through m must fit in the unoccupied residues.
        prefix = [(m, sum(largest[s] >= p for s in range(1, k // m + 1)))
                  for m in layers[0][1:]]
        # Above sqrt(k), primes with the same number of multiples have
        # interchangeable labels: no integer in range contains two of them.
        copies = (sum(k // q == k // p for q in search_primes[i:])
                  if p * p > k else 1)
        stages.append((p, prefix, layers[1:], updates, copies))

    bits = [1 << x for x in range(k)]
    full = (1 << k) - 1
    count = getattr(int, "bit_count", lambda x: bin(x).count("1"))
    units = [u for u in range(1, k) if gcd(u, k) == 1]
    weight = [None] * (k + 1)
    value = [None] * (k + 1)
    value[1] = 0

    def twice(mask):
        return mask | (mask << k)

    def finish(free):
        # Each pair prime needs just x and x+f(2). The available edges
        # along this step form paths and cycles. A path's end edge belongs
        # to some maximum matching, as does any chosen edge of a cycle.
        for p in pairs:
            step = weight[2]
            starts = free & (twice(free) >> step)
            if not starts:
                return False
            ends = starts & ~(twice(starts) >> (k - step))
            choices = ends or starts
            b = choices & -choices
            x = b.bit_length() - 1
            weight[p] = x
            free ^= b | bits[(x + step) % k]

        if count(free) != len(singles):
            raise ArithmeticError("Incorrect number of remaining residues")
        for p in singles:
            b = free & -free
            weight[p] = b.bit_length() - 1
            free ^= b
        return True

    def visit(i, free, lower):
        if i == len(stages):
            return finish(free)

        p, prefix, higher, updates, copies = stages[i]
        choices, doubled_free, shape = free, twice(free), bits[0]
        for m, needed in prefix:
            y = value[m]
            choices &= doubled_free >> y
            if count(choices) < needed:
                return False
            shape |= bits[y]

        choices &= -1 << lower
        first = twice(shape)
        extra = [(e, twice(sum(bits[value[m]] for m in ms)))
                 for e, ms in enumerate(higher, 2)]

        # Multiplication by a unit relabels the cyclic group. At the first
        # two stages omit equivalent choices only if earlier labels are fixed.
        sym = ()
        if p == 2:
            sym = units
        elif p == 3:
            sym = [u for u in units if u * weight[2] % k == weight[2]]

        while count(choices) >= copies:
            b = choices & -choices
            choices ^= b
            x = b.bit_length() - 1
            for u in sym:
                choices &= ~bits[u * x % k]

            # The first translated layer fits by construction. Check each
            # higher layer against both earlier stages and this prime's layers.
            remaining = free ^ ((first >> (k - x)) & full)
            for e, mask in extra:
                block = (mask >> (k - (e * x) % k)) & full
                if block & ~remaining:
                    break
                remaining ^= block
            else:
                weight[p] = x
                for n, e, m in updates:
                    value[n] = (e * x + value[m]) % k
                if visit(i + 1, remaining, x + 1 if copies > 1 else 0):
                    return True
        return False

    if not visit(0, full ^ bits[0], 0):
        return False

    # Independently reconstruct a successful map and check the statement directly.
    f = [0] * (k + 1)
    for n in range(2, k + 1):
        p = largest[n]
        f[n] = (f[n // p] + weight[p]) % k
    if set(f[1:]) != set(range(k)) or any(
        f[i * j] != (f[i] + f[j]) % k
        for i in range(1, k + 1) for j in range(1, k // i + 1)
    ):
        raise ArithmeticError("Constructed map failed direct verification")
    return True


k = json.loads('{"k": 195}')["k"]
exists = admits_map(k)
reason = (
    f"A bijection into the additive group modulo {k} satisfies every required product identity."
    if exists else
    f"Every abelian group of order {k} is cyclic, and exhaustive search ruled out every bijective prime-sum labeling modulo {k}."
)
print(json.dumps({"refutes": not exists, "reason": reason}))
```
