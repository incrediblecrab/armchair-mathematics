```python
from collections import Counter
from fractions import Fraction
from math import factorial, prod

def partitions(n, cap=None):
    if n == 0:
        yield ()
        return
    for j in range(min(n, cap if cap is not None else n), 0, -1):
        for rest in partitions(n - j, j):
            yield (j,) + rest

for a in (5, 6, 7):
    n = a * a
    fact = [factorial(i) for i in range(n + 1)]
    order = fact[n] // 2
    degree = fact[n] // (fact[a] ** a * fact[a])

    # One orbit of d blocks contributes d times each return-cycle length.
    returns = list(partitions(a))
    packets = {
        d: [tuple(d * j for j in p) for p in returns]
        for d in range(1, a + 1)
    }
    # covered[b] contains types on b blocks; sets discard duplicate witnesses.
    covered = [{()}]
    for b in range(1, a + 1):
        covered.append({
            tuple(sorted(prior + packet, reverse=True))
            for d in range(1, b + 1)
            for prior in covered[b - d]
            for packet in packets[d]
        })

    even_count = D = even_types = covered_even_types = 0
    for p in partitions(n):
        if (n - len(p)) % 2:
            continue
        z = prod(j**m * fact[m] for j, m in Counter(p).items())
        size, remainder = divmod(fact[n], z)
        assert remainder == 0
        even_count += size
        even_types += 1
        if p in covered[a]:
            covered_even_types += 1
        else:
            D += size

    assert even_count == order
    delta = Fraction(D, order)
    print(f"a={a}, n={n}, action_degree={degree}, |A_n|={order}")
    print(f"covered_even_types={covered_even_types}/{even_types}, "
          f"total_even_weight={Fraction(even_count, order)}")
    print(f"D={D}, delta={delta} (~{float(delta):.8f}), "
          f"325D-89|A_n|={325 * D - 89 * order}", flush=True)
```
