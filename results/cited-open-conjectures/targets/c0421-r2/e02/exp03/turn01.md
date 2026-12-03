```python
import numpy as np
from sympy import nextprime, n_order

ds = (11, 19, 31)
primes = []
p = 5000
while len(primes) < 6:
    p = int(nextprime(p))
    if all(n_order(p, d) == d - 1 for d in ds):
        primes.append(p)
print("First six simultaneous primitive-root primes:", primes)

def coefficients(p, c):
    """All coefficients of (1 - 2T + T^2/c)^n by polynomial multiplication."""
    e = (p - 1) // 2
    a = np.array([1], dtype=np.int64)
    b = np.array([1, p - 2, pow(c, -1, p)], dtype=np.int64)
    while e:
        if e & 1:
            a = np.convolve(a, b) % p
        e //= 2
        if e:
            b = np.convolve(b, b) % p
    return a

def certify_cover(p, cs, first):
    # Independent Rodrigues formula, grouped by the claimed vanishing row.
    n = (p - 1) // 2
    fact = [1] * p
    for j in range(1, p):
        fact[j] = fact[j-1] * j % p
    invfact = [pow(v, -1, p) for v in fact]
    def choose(a, b):
        return fact[a] * invfact[b] * invfact[a-b] % p
    for r in map(int, np.unique(first)):
        x = cs[first == r]
        v = np.zeros_like(x)
        for k in range(r // 2 + 1):
            t = (-1)**k * choose(r, k) * choose(2*r - 2*k, r)
            v = (v*x + t) % p
        assert np.all(v == 0)  # v = 2^r Q_r(x)
    assert len(set(map(int, cs))) == n and all(pow(int(c), n, p) == p-1 for c in cs)
    print("Verified product remainder zero modulo Y^n+1; (c,r) certificate:",
          list(zip(cs.tolist(), first.tolist())))

totals = np.zeros(5, dtype=np.int64)
wins = ties = 0
for p in primes:
    n = (p - 1) // 2
    assert 2*p**3 < 2**63  # bounds even the unreduced convolution sums
    cs = np.array([c for c in range(1, p) if pow(c, n, p) == p-1], dtype=np.int64)
    assert len(cs) == n
    rows = [{p*i//d for i in range(1, (d+1)//2)} for d in ds]
    target = set.union(*rows)
    shifted = {r+1 for r in target}
    assert len(target) == len(shifted) == 29 and max(shifted) <= n

    prev = np.ones_like(cs)
    cur = prev.copy()
    prod = prev.copy()
    first = np.full(n, -1, dtype=np.int64)
    selected = {}
    S = 0
    for r in range(1, n):
        inv = pow(r+1, -1, p)
        a, b = (2*r+1)*inv % p, r*inv % p
        nxt = ((a*cur)*(cs if r & 1 else 1) - b*prev) % p
        prev, cur = cur, nxt
        prod = prod*cur % p
        zero = cur == 0
        S += int(zero.sum())
        first[(first < 0) & zero] = r+1
        if r+1 in target or r+1 in shifted:
            selected[r+1] = zero

    def hits(rs):
        return np.logical_or.reduce([selected[r] for r in rs])

    h = [hits(rs) for rs in rows]
    exclusive = [h[j] & ~(h[(j+1)%3] | h[(j+2)%3]) for j in range(3)]
    u, ctrl = hits(target), hits(shifted)
    alive = first < 0
    assert np.array_equal(alive, prod != 0) and not np.any(alive & u)

    print(f"\np={p} n={n}")
    print("family hits:", [int(x.sum()) for x in h],
          "exclusive:", [int(x.sum()) for x in exclusive])
    print("target union, shifted union, common:", int(u.sum()), int(ctrl.sum()), int((u & ctrl).sum()))
    print("additional columns hit by remaining rows:", int((~u & ~alive).sum()),
          "full survivors:", int(alive.sum()), "full row-column incidences S:", S)

    for j, mask in enumerate(exclusive):
        if mask.any():
            c = int(cs[np.flatnonzero(mask)[0]])
            a = coefficients(p, c)
            half_hits = sorted(r for r in rows[j] if a[r] == 0)
            assert half_hits
            assert all(a[r] != 0 for k in range(3) if k != j for r in rows[k])
            print("exclusive (d,c,vanishing rows):", ds[j], c, half_hits)

    if alive.any():
        j = int(np.flatnonzero(alive)[0])
        c = int(cs[j])
        a = coefficients(p, c)
        v = 1
        for r in range(n+1):
            v = v * int(a[r]) * pow(c, r//2, p) % p
        assert v == int(prod[j]) != 0
        print("survivor (c,c^n mod p,product mod p):", c, pow(c, n, p), v)
    else:
        certify_cover(p, cs, first)

    totals += [n, int(u.sum()), int(ctrl.sum()), int(alive.sum()), S]
    wins += int(u.sum() > ctrl.sum())
    ties += int(u.sum() == ctrl.sum())

print("\nTotals (nonresidues,target hits,shifted hits,full survivors,S):", totals.tolist())
print("Target wins/ties/losses:", wins, ties, len(primes)-wins-ties)
```
