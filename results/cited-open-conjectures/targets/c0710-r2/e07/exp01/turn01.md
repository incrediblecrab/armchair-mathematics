```python
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt, prod


def steps(H):
    groups = []
    for p in range(3, H + 1, 2):
        if any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            continue
        powers = []
        r = p
        while r <= H:
            powers.append(r)
            r *= p
        groups.append(powers)

    even = []
    e = 1
    while (w := 1 << max(e - 2, 0)) <= H:
        even.append((1 << e, 2, (w,)))
        e += 1

    for n, variants in ((6, [(1, 1, ())]), (5, even)):
        for chosen in combinations(groups, n):
            for odd in product(*chosen):
                oddpart = prod(odd)
                for twopart, b, extra in variants:
                    yield oddpart * twopart, b, sorted(odd + extra, reverse=True)


def search(H, target):
    def square(n):
        return n >= 0 and isqrt(n) ** 2 == n

    benchmark = [i for i in range(H + 1) if square(1 + 24 * i)]
    assert len(benchmark) + 1 == target

    # Bit j+H represents offset j. These sieves discard only proven nonsquares.
    moduli = (64, 63, 65, 11, 17)
    full = (1 << (2 * H + 1)) - 1
    ranges = [full ^ ((1 << g) - 1) for g in range(H + 1)]

    @lru_cache(None)
    def sieve(M, qmod):
        residues = {x * x % M for x in range(M)}
        return {
            s: sum(1 << (j + H) for j in range(-H, H + 1)
                   if (s + j * qmod) % M in residues)
            for s in residues
        }

    capped = retained = seeded_steps = seeds = winning_seeds = best = 0
    witness = None
    for q, b, w in steps(H):
        capped += 1
        P = prod(w)
        top = prod(w[:3])
        if top**2 > H * P or (w[0] * prod(w[3:]))**2 > H * P:
            continue
        retained += 1
        d = b * top
        tables = [sieve(M, q % M) for M in moduli]
        before = seeds

        for m in range(1, isqrt(H * q) // d + 1):
            t = m * d
            # t divides g*q exactly when g is a multiple of stride.
            stride = t // gcd(t, q)
            gmin = (t * t + q - 1) // q
            first = (gmin + stride - 1) // stride * stride
            for g in range(first, H + 1, stride):
                twice_u = g * q // t - t
                if twice_u % 2:
                    continue
                u = twice_u // 2
                if gcd(u, q) != 1:
                    continue
                seeds += 1
                s = u * u
                assert (u + t)**2 == s + g * q

                mask = ranges[g]
                for M, table in zip(moduli, tables):
                    mask &= table[s % M]
                upper = mask.bit_count()
                if upper <= best and upper < target:
                    continue

                hits = []
                while mask:
                    bit = mask & -mask
                    j = bit.bit_length() - 1 - H
                    if square(s + j * q):
                        hits.append(j)
                    mask ^= bit
                assert 0 in hits and g in hits

                left = local_best = 0
                for right, j in enumerate(hits):
                    while j - hits[left] > H:
                        left += 1
                    count = right - left + 1
                    local_best = max(local_best, count)
                    if count > best:
                        best = count
                        start = min(0, hits[left])
                        assert g - H <= start <= 0
                        witness = (s + start * q, q, H + 1)
                winning_seeds += (local_best >= target)
        seeded_steps += (seeds > before)

    print(dict(H=H, target=target, benchmark_indices=benchmark,
               weight_capped_steps=capped, steps_after_both_inequalities=retained,
               steps_with_coprime_seed=seeded_steps, coprime_pair_seeds=seeds,
               winning_seeds=winning_seeds, best_among_seed_windows=best), flush=True)
    if witness is not None:
        a, q, N = witness
        indices = [i for i in range(N) if square(a + i * q)]
        assert len(indices) == best and gcd(a, q) == 1
        print(dict(a=a, q=q, N=N, square_indices=indices,
                   roots=[isqrt(a + i * q) for i in indices],
                   counterexample=(len(indices) > len(benchmark))), flush=True)


search(56, 13)
search(69, 14)
```
