```python
from itertools import product, accumulate

def compositions(k, length):
    if length == 1:
        yield (k,)
    else:
        for x in range(k + 1):
            for tail in compositions(k - x, length - 1):
                yield (x,) + tail

def make_counter(n, k, D):
    m = 2*n - 1
    L = m - 1
    cols, ids = [], []
    for parity in (0, 1):
        active = range(parity, m, 2)  # row numbers are zero-based here
        vectors = []
        for xs in product(range(k + 1), repeat=len(active)):
            if sum(xs) <= k:  # all active rows lie on one zigzag path
                v = [0]*m
                for r, x in zip(active, xs):
                    v[r] = x
                vectors.append(tuple(v))
        vectors.sort(key=lambda v: (sum(v), v))
        cols.append(vectors)
        ids.append({v: j for j, v in enumerate(vectors)})

    # Pack coefficient vectors in a radix exceeding every unrestricted count.
    upper = [1] + [0]*D
    for d in range(1, D + 1):
        for r in range(d % 2, m, 2):
            for j in range(d, D + 1):
                upper[j] += upper[j-d]
    bits = max(upper).bit_length()
    mask = (1 << (bits*(D+1))) - 1
    digit = (1 << bits) - 1

    # Pack path sums in separate lanes. The high bit flags a sum exceeding k.
    high = 1 << (m*k).bit_length()
    lane = high.bit_length()
    walks = [(0,) + tuple(accumulate(steps))
             for steps in product((-1, 1), repeat=L)]
    tables = []
    for t in range(-1, D+L+1):
        paths = []
        for w in walks:
            start = t - max(w)
            if start % 2 == 0 and start + min(w) >= -1:
                paths.append(tuple(start + a for a in w))
        units = sum(1 << (lane*j) for j in range(len(paths)))
        contrib = []
        for s in range(t-L, t+1):
            row_masks = [sum(1 << (lane*j) for j, p in enumerate(paths)
                             if p[r] == s) for r in range(m)]
            contrib.append([sum(x*b for x, b in zip(v, row_masks))
                            for v in cols[s % 2]])
        choices = [(idx, bits*max(t, 0)*sum(v), contrib[-1][idx])
                   for idx, v in enumerate(cols[t % 2])]
        tables.append((t, contrib[:-1], choices, units*(high-1-k), units*high))

    def count(b):
        minus, zero = [0]*m, [0]*m
        for c in range(1, n):
            minus[2*c-1] = b[c]
        zero[0], zero[-1] = b[0], b[-1]
        fixed = {-1: ids[1][tuple(minus)], 0: ids[0][tuple(zero)]}
        states = {(0,)*L: 1}
        for t, past, choices, bias, flags in tables:
            if t <= 0:
                choices = [choices[fixed[t]]]
            elif t > D:
                choices = choices[:1]
            nxt = {}
            for h, poly in states.items():
                old = bias + sum(tab[idx] for tab, idx in zip(past, h))
                h1 = h[1:]
                valuation = ((poly & -poly).bit_length()-1)//bits
                limit = bits*(D-valuation)
                for idx, shift, added in choices:
                    if shift > limit:
                        break
                    if (old + added) & flags:
                        continue
                    key = h1 + (idx,)
                    nxt[key] = nxt.get(key, 0) + ((poly << shift) & mask)
            states = nxt
        assert set(states) == {(0,)*L}
        packed = states[(0,)*L]
        return [(packed >> (j*bits)) & digit for j in range(D+1)]
    return count

def displayed_product(b, D):
    n, k = len(b)-1, sum(b)
    M = 2*(n+k)
    a = [1] + [0]*D

    def factors(start, step, power):
        for d in range(start, D+1, step):
            for _ in range(abs(power)):
                if power > 0:
                    for j in range(D, d-1, -1):
                        a[j] -= a[j-d]
                else:
                    for j in range(d, D+1):
                        a[j] += a[j-d]

    factors(M, M, n)
    factors(2, 2, -1)
    factors(1, 1, 1-n)
    lam = [sum(b[i:]) for i in range(n+1)]
    for i in range(1, n+1):
        for j in range(i+1, n+1):
            for s in (lam[i]-lam[j]-i+j, lam[i]+lam[j]+2*n-i-j+1):
                assert 0 < s < M
                factors(s, M, 1)
                factors(M-s, M, 1)
    return a

def euler_exponents(F):
    p, D = F.copy(), len(F)-1
    assert p[0] == 1
    E = [0]
    for d in range(1, D+1):
        e = p[d]
        E.append(e)
        if e:
            coeff = [1]
            for j in range(1, D//d+1):
                coeff.append(coeff[-1]*(j-1-e)//j)
            for s in range(D, d-1, -1):
                p[s] += sum(coeff[j]*p[s-j*d] for j in range(1, s//d+1))
    assert p == [1]+[0]*D
    return E

totals = [0]*6  # cases, mixed, positive degrees, period pairs, failed cases of each kind
for n, k in product((2, 3), range(1, 5)):
    M = 2*(n+k)
    D = 2*M
    count = make_counter(n, k, D)
    cases = mixed = unequal = nonperiodic = 0
    endpoints = []
    for b in compositions(k, n+1):
        F = count(b)
        G = displayed_product(b, D)
        E = euler_exponents(F)
        cases += 1
        mixed += sum(x > 0 for x in b) >= 2
        endpoints.append(F[D])
        d = next((j for j in range(D+1) if F[j] != G[j]), None)
        r = next((j for j in range(1, M+1) if E[j] != E[j+M]), None)
        if d is not None:
            unequal += 1
            print("COEFFICIENT", n, k, b, d, F[d], G[d], flush=True)
        if r is not None:
            nonperiodic += 1
            print("PERIOD", n, k, b, r, E[r], E[r+M], flush=True)
        if b == (1, 1, 1, 1):
            print("MIXED EXAMPLE", b, "F =", F, "E blocks =", E[1:M+1], E[M+1:])
    print("n k M D cases mixed coefficient-failures period-failures endpoint-range:",
          n, k, M, D, cases, mixed, unequal, nonperiodic, (min(endpoints), max(endpoints)),
          flush=True)
    for j, v in enumerate((cases, mixed, cases*D, cases*M, unequal, nonperiodic)):
        totals[j] += v
print("TOTALS", totals)
```
