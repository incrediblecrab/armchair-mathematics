```python
from itertools import accumulate, combinations
from math import comb, factorial
from fractions import Fraction

def differences(values, m):
    a = values[:m + 2]
    c = []
    for _ in range(m + 1):
        c.append(a[0])
        a = [y - x for x, y in zip(a, a[1:])]
    assert a == [0], "extra interpolation point failed"
    return c

def linear(values, m):
    return sum(Fraction((-1)**(k-1) * v, k)
               for k, v in enumerate(differences(values, m)) if k)

def power_numerators(c):
    # Return coefficients in the power basis, all scaled by m!.
    m = len(c) - 1
    d = factorial(m)
    p = [c[m]]
    for k in range(m - 1, -1, -1):
        p = [c[k] * (d // factorial(k)) - k * p[0]] + [
            a - k*b for a, b in zip(p, p[1:])] + [p[-1]]
    return p

def cap_boundary(lam, mu, T):
    # Delete the last first-row cell. It has only the penultimate cell
    # as a predecessor cover and no successors, for each specified cap.
    assert lam[0] >= lam[1] + 2
    hi = (lam[0] - 1,) + lam[1:]
    lo = mu + (0,) * (len(hi) - len(mu))
    states = []
    def build(s):
        i = len(s)
        if i == len(hi):
            states.append(s)
            return
        end = min(hi[i], max(s[-1] - 1, 0)) if i else hi[i]
        for j in range(lo[i], end + 1):
            build(s + (j,))
    build(())
    idx = {s: i for i, s in enumerate(states)}
    edges = []
    for i, s in enumerate(states):
        for j in range(len(s)):
            u = s[:j] + (s[j] + 1,) + s[j+1:]
            if u in idx:
                edges.append((j, u[j], i, idx[u]))
    edges = [(i, j) for _, _, i, j in sorted(edges)]
    rev = edges[::-1]
    marked = [i for i, s in enumerate(states) if s[0] == hi[0]]
    a = [int(s == lo) for s in states]
    b = [int(s == hi) for s in states]
    left, right = [], []
    for k in range(T + 1):
        left.append([a[i] for i in marked])
        right.append([b[i] for i in marked])
        if k != T:
            for i, j in edges:
                a[j] += a[i]
            for i, j in rev:
                b[i] += b[j]
    for t in range(1, T + 1):
        prev, f = 0, []
        for x in range(1, t + 1):
            # Cut the multichain after x levels: marked cell has value <= x.
            v = sum(a*b for a, b in zip(left[x], right[t-x]))
            f.append(v - prev)
            prev = v
        assert min(f) >= 0
        yield t, f

def endpoints(lam, mu, r, length, wide):
    outer, inner = list(lam), list(mu)
    E = r + lam[0]
    for j in range(1, r + 1):
        i = r + 1 - j
        start = E - int(j in wide)
        E = start + length - 1
        outer.insert(0, E - i + 1)
        inner.insert(0, start - i)
    for p in (outer, inner):
        assert all(a > b for a, b in zip(p, p[1:])) and p[-1] > 0
    return tuple(outer), tuple(inner)

def two_level_count(lam, mu):
    # Independently count intermediate strict partitions, row by row.
    prev = {lam[0] + 1: 1}
    for i, h in enumerate(lam):
        lo = mu[i] if i < len(mu) else 0
        prev = {j: sum(v for k, v in prev.items() if not j or j < k)
                for j in range(lo, h + 1)}
    return sum(prev.values())

def search(lam, mu, length, rmin, rmax):
    n = sum(lam) - sum(mu)
    T = n + length*rmax + 1
    keys = [(r, w) for r in range(rmin, rmax+1)
            for w in combinations(range(1, r+1), 2)]
    counts = {key: [0] for key in keys}
    signed = {r: [0] for r in range(rmin, rmax+1)}
    bare = [0]
    for t, f in cap_boundary(lam, mu, T):
        # f[x-1] counts fillings for EACH fixed last pair (x,y), x<=y<=t.
        tail = range(t, 0, -1)
        bare.append(sum(a*b for a, b in zip(f, tail)))
        for r in signed:
            # S = inclusive prefix sum, H = delay by one. Summing the
            # nonempty IE selections at a seam gives minus its violation
            # indicator. A narrow violation transfers by H*S^length,
            # a wide violation by (t+1)*H*S^(length-1).
            q, k = t-r, length*r
            v = sum(comb(q-x+k-1, k-1) * f[x-1] for x in range(1, q+1))
            signed[r].append((-1)**r * (t+1)**2 * v)

        unconstrained = [comb(z+length-3, length-2) for z in range(1, t+1)]
        def walk(r, w, f):
            total = sum(a*b for a, b in zip(f, tail))
            if (r, w) in counts:
                counts[r, w].append(total)
            if r == rmax:
                return
            s = f
            for _ in range(length-1):
                s = list(accumulate(s))
            s = [0] + s[:-1]
            free = [total*a for a in unconstrained]
            # Full weak seam = unconstrained minus violation.
            walk(r+1, w, [a-b for a, b in zip(free, accumulate(s))])
            if len(w) < 2:
                walk(r+1, w+(r+1,), [a-(t+1)*b for a, b in zip(free, s)])
        walk(0, (), f)

    print("CAP", lam, mu, "bare L", linear(bare, n), flush=True)
    pos = zero = neg = 0
    first_hit = None
    for r in signed:
        m = n + r*length
        L = linear(signed[r], m)
        two = []
        for rr, w in keys:
            if rr != r:
                continue
            v = counts[r, w]
            outer, inner = endpoints(lam, mu, r, length, w)
            assert v[1] == 1 and v[2] == two_level_count(outer, inner)
            assert sum(outer)-sum(inner) == m
            c = differences(v, m)
            assert c[0] == 0 and min(c[1:]) > 0
            p = power_numerators(c)
            assert Fraction(p[1], factorial(m)) == L
            pos += sum(a > 0 for a in p[1:])
            zero += sum(a == 0 for a in p[1:])
            neg += sum(a < 0 for a in p[1:])
            two.append(v[2])
            if min(p) < 0 and first_hit is None:
                j = next(i for i, a in enumerate(p) if a < 0)
                first_hit = (r, w, outer, inner, j, Fraction(p[j], factorial(m)), c)
        print("r,m,placements,L,Omega(2) range:", r, m, len(two), L,
              (min(two), max(two)), flush=True)
    print("positive/zero/negative positive-degree coefficients:", pos, zero, neg)
    if first_hit:
        print("HIT (r, wide seams from cap, lambda, mu, degree, coeff, c_k):", first_hit)
    print(flush=True)

search((8,6,5,3,1), (5,2), 4, 4, 10)
for mu in ((3,1), (3,), (2,1)):
    search((16,14,12,10,8,6), mu, 3, 3, 8)
```
