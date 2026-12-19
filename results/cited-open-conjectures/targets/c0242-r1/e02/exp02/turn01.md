```python
from collections import Counter, defaultdict
from itertools import count, islice
from sympy import isprime, prevprime

Q = 1_000_000_007
FULL = (1 << 24) - 1
primes = list(islice((p for p in count(1 + 24 * (8300 // 24), 24)
                      if p > 8300 and isprime(p)), 12))
inv = [0, 1]
for i in range(2, max(primes) + 1):
    inv.append(-((Q // i) * inv[Q % i]) % Q)

def moment_weights(n):
    rows = []
    w = 1
    for k in range(n + 1):
        x = n - 2*k
        u = w*x % Q
        v = u*x % Q
        rows.append((w, u, v, v*x % Q))
        if k < n:
            w = -w*(n-k)*inv[k+1] % Q
    assert w == (-1)**n % Q
    return rows

def half_sums(columns, sign):
    sums = [(0, 0, 0, 0)]
    for col in columns:
        a, b, c, d = (sign*x for x in col)
        sums += [((s+a) % Q, (t+b) % Q, (u+c) % Q, (v+d) % Q)
                 for s, t, u, v in sums]
    return sums  # Index is the 12-bit subset mask.

def exact_moments(p, n, a, selected):
    e = (p-1)//24
    moments = [0]*4
    support_size = 0
    binom = 1
    for k in range(n+1):
        if pow(k-a, e, p) in selected:
            support_size += 1
            term = -binom if k % 2 else binom
            for j in range(4):
                moments[j] += term
                term *= n-2*k
        if k < n:
            binom = binom*(n-k)//(k+1)
    assert binom == 1 and 0 < support_size < n+1
    return support_size, tuple(moments)

# Each summary row counts triples, then nonconstant masks passing
# the first 1, 2, 3, or 4 centered moments modulo Q, respectively.
by_symmetry = defaultdict(lambda: [0]*5)
total = [0]*5
sizes = set()
exact_hits = 0

for p in primes:
    e = (p-1)//24
    powers = [pow(x, e, p) for x in range(p)]
    roots = sorted(set(powers[1:]))
    assert len(roots) == 24
    root_id = {r: i for i, r in enumerate(roots)}
    ids = [-1] + [root_id[r] for r in powers[1:]]
    eligible = []
    subtotal = [0]*5

    for c in range(2, 13):
        n = p-c
        if int(prevprime(n+2)) > n-3:  # Largest prime <= n+1.
            continue
        assert 23*e <= n-4
        eligible.append(c)
        sizes.add(n)
        weights = moment_weights(n)

        for a in range(n+1, p):
            # For 0 <= k <= n < a, (k-a) mod p equals p-a+k.
            labels = ids[p-a:p-a+n+1]
            assert len(labels) == n+1 and len(set(labels)) == 24 and -1 not in labels
            cols = [[0]*4 for _ in roots]
            for i, (w, x, y, z) in zip(labels, weights):
                col = cols[i]
                col[0] += w
                col[1] += x
                col[2] += y
                col[3] += z
            cols = [tuple(x % Q for x in col) for col in cols]
            left = half_sums(cols[:12], 1)
            right = half_sums(cols[12:], -1)
            assert left[-1] == right[-1]  # The full mask must match.

            stats = [1]
            for d in (1, 2, 3):
                counts = Counter(v[:d] for v in left)
                stats.append(sum(counts[r[:d]] for r in right) - 2)

            lookup = defaultdict(list)
            for lo, value in enumerate(left):
                lookup[value].append(lo)
            matches = 0
            constants = set()
            for hi, target in enumerate(right):
                for lo in lookup.get(target, ()):
                    mask = lo | (hi << 12)
                    if mask in (0, FULL):
                        constants.add(mask)
                        continue
                    matches += 1
                    selected = {roots[i] for i in range(24) if (mask >> i) & 1}
                    support, moments = exact_moments(p, n, a, selected)
                    assert all(x % Q == 0 for x in moments)
                    if moments == (0, 0, 0, 0):
                        exact_hits += 1
                        print("CERTIFICATE:", dict(p=p, c=c, n=n, a=a,
                              exponent=e, selected_roots=sorted(selected),
                              support_size=support, centered_moments=moments), flush=True)
                    else:
                        print("Rejected integer match:", p, c, a, sorted(selected),
                              "first nonzero moment:", next((j, x) for j, x
                              in enumerate(moments) if x), flush=True)
            assert constants == {0, FULL}
            stats.append(matches)
            assert all(x >= y for x, y in zip(stats[1:], stats[2:]))
            group = by_symmetry[((2*a-n) % p == 0, e % 2)]
            for j, value in enumerate(stats):
                subtotal[j] += value
                group[j] += value
                total[j] += value
    print("p, eligible c, [triples, pass1, pass2, pass3, pass4]:",
          p, eligible, subtotal, flush=True)

print("By (2a == n mod p, exponent mod 2):", dict(sorted(by_symmetry.items())))
print("Distinct n:", len(sizes), "range:", (min(sizes), max(sizes)))
print("Totals [triples, pass1, pass2, pass3, pass4]:", total)
print("Nonconstant mask instances covered:", total[0]*(FULL-1))
print("Integer-certified counterexample instances:", exact_hits)
```
