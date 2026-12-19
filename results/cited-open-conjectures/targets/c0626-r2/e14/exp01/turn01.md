```python
from functools import lru_cache
from itertools import product
from math import comb

def experiment(d):
    q = 2*d
    heavy = q - 1
    light = (d-1, d-1, d-1, 4)
    caps = tuple(heavy + c for c in light)
    assert sum(caps) == 3*q + (2*q + d - 2) - 1

    def profiles(L):
        # t is the number picked in fiber 11; X and Y are coordinate sums.
        for t in range(min(caps[3], L) + 1):
            for X, Y in product(range(0, L + 1, q), repeat=2):
                r = (L-X-Y+t, X-t, Y-t, t)
                if all(0 <= n <= cap for n, cap in zip(r, caps)):
                    yield r

    @lru_cache(None)
    def row(c, n, step):
        return tuple(((step*j) % d, comb(c, j)*comb(heavy, n-j))
                     for j in range(max(0, n-heavy), min(c, n) + 1))

    prof = {L: tuple(profiles(L)) for L in (q, 3*q)}

    def indexed_count(L, steps):
        total = 0
        for r in prof[L]:
            a = [0]*d
            a[r[3] % d] = 1  # base height of the selected fiber-11 terms
            for c, n, s in zip(light, r, steps):
                b = [0]*d
                for shift, w in row(c, n, s):
                    for z, count in enumerate(a):
                        b[(z+shift) % d] += count*w
                a = b
            total += a[0]
        return total

    unit = (1, 1, 1, 1)
    nshort, nlong = (indexed_count(L, unit) for L in (q, 3*q))
    j = (1, 1, d-2)
    witness_weight = 1
    for u in j:
        witness_weight *= comb(d-1, u)*comb(heavy, q-u)
    assert sum(j) == d and nshort == 0 and nlong >= witness_weight > 0
    print(f"d={d} q={q} T={sum(caps)} N_q={nshort} N_3q={nlong} "
          f"indexed_choices_for_witness={witness_weight}")

    if d == 8:
        values = []
        for steps in product(range(1, d, 2), repeat=4):
            assert indexed_count(q, steps) == 0
            values.append((indexed_count(3*q, steps), steps))
        assert min(values)[0] > 0
        print("all odd-step assignments at d=8:", len(values),
              "minimum (N_3q, steps):", min(values),
              "maximum (N_3q, steps):", max(values))

for d in (8, 16, 32, 64):
    experiment(d)
```
