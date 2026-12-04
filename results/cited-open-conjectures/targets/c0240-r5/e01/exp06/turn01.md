```python
from itertools import product
from math import prod
from time import monotonic

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def experiment(D, e):
    d = len(D)
    shifts = [({(x+s) % 7 for x in D}, (e+s) % 7) for s in range(7)]

    def signature(p):
        support = {i for i in range(7) if p[i]}
        E = M = U = 0
        for s, (F, h) in enumerate(shifts):
            if support <= F:
                E |= 1 << s
            elif support <= F | {h}:
                if p[h] == 1:
                    M |= 1 << s
                elif p[h] == 2:
                    U |= 1 << s
        return E, M, U

    groups = {}
    for p in product(range(4), repeat=7):
        k = signature(p)
        if k[0] | k[1]:
            groups.setdefault(k, []).append(p)

    def coefficients(ps):
        c = {}
        for p in ps:
            term = (p.count(2), p.count(3))
            c[term] = c.get(term, 0) + 1
        return c

    def evaluate(c, m):
        return sum(n * (m-1)**i * (2**m-m-1)**j for (i, j), n in c.items())

    C = {k: coefficients(ps) for k, ps in groups.items()}
    keys = sorted(C, key=lambda k: (-evaluate(C[k], 3), k))
    N = len(keys)
    full = (1 << N) - 1
    T = [E | M | U for E, M, U in keys]
    adj = []
    for i, (E, M, U) in enumerate(keys):
        adj.append(sum(1 << j for j, (f, g, h) in enumerate(keys)
                       if (E & T[j]) or (f & T[i]) or (M & g)))
        assert adj[-1] >> i & 1
    bad = [full ^ a for a in adj]

    # A sole possible shift, marked at its exception, forces the whole
    # clique into that canonical box. Otherwise split on whether some
    # vertex has only one possible shift; by rotation take that shift as 0.
    allowed = sum(1 << i for i, (E, M, U) in enumerate(keys)
                  if T[i].bit_count() > 1 or E)
    ambiguous = sum(1 << i for i in range(N) if T[i].bit_count() > 1)
    common0 = allowed & sum(1 << i for i in range(N) if T[i] & 1)

    # In common0, a noncanonical clique must use an unmarked singleton
    # at e. Deleting its other omissions can only enlarge its neighborhood.
    anchor = keys.index(signature(tuple(2 if i == e else 0 for i in range(7))))
    roots = (common0 & adj[anchor], ambiguous)
    canonical = [i for i, (E, M, U) in enumerate(keys) if (E | M) & 1]
    raw = sum(map(len, groups.values()))
    print("pattern", D, e, "profiles", raw, "signatures", N,
          "root sizes", [r.bit_count() for r in roots], flush=True)

    def certificate(chosen, m):
        ps = [p for i in bits(chosen) for p in groups[keys[i]]]
        maxima = []
        for p in sorted(ps, key=sum, reverse=True):
            if not any(all(a <= b for a, b in zip(p, q)) for q in maxima):
                maxima.append(p)
        for p in maxima:
            for q in maxima:
                assert any(p[h] + q[h] <= 2 and
                           all(p[i] == q[i] == 0 for i in range(7)
                               if i not in F and i != h)
                           for F, h in shifts)
        w = (1, 1, m-1, 2**m-m-1)
        size = sum(prod(w[a] for a in p) for p in product(range(4), repeat=7)
                   if any(all(a <= b for a, b in zip(p, q)) for q in maxima))
        assert size > 1 << (d*m+1)
        print("WITNESS", D, e, "m", m, "size", size, "threshold", 1 << (d*m+1),
              "downward generators", sorted(''.join(map(str, p)) for p in maxima),
              flush=True)

    for m in range(3, 21):
        weight = [evaluate(C[k], m) for k in keys]
        target = 1 << (d*m+1)
        assert sum(weight[i] for i in canonical) == target
        calls = 0
        deadline = monotonic() + (6 if m <= 6 else 2.5)

        def search(P, gap, chosen):
            nonlocal calls
            calls += 1
            if calls % 32 == 0 and monotonic() > deadline:
                raise TimeoutError
            if gap < 0:
                return chosen
            if sum(weight[i] for i in bits(P)) <= gap:
                return None
            forced = sum(1 << i for i in bits(P) if not (bad[i] & P))
            if forced:
                return search(P ^ forced, gap - sum(weight[i] for i in bits(forced)),
                              chosen | forced)

            # Color the compatibility graph by independent sets. Each
            # prefix bound sums the largest weight in each color so far.
            R, bound, order = P, 0, []
            while R:
                Q, largest = R, 0
                while Q:
                    b = Q & -Q
                    i = b.bit_length() - 1
                    R ^= b
                    Q &= bad[i]
                    largest = max(largest, weight[i])
                    order.append((i, bound + largest))
                bound += largest
            for i, upper in reversed(order):
                if upper <= gap:
                    break
                b = 1 << i
                P ^= b
                found = search(P & adj[i], gap - weight[i], chosen | b)
                if found is not None:
                    return found
            return None

        try:
            for r in roots:
                found = search(r, target, 0)
                if found is not None:
                    certificate(found, m)
                    break
            else:
                print("m", m, "exact maximum", target, "nodes", calls, flush=True)
                continue
            return
        except TimeoutError:
            print("m", m, "UNRESOLVED", "nodes", calls, flush=True)

    # For larger m, after removing canonical-forcing vertices, a clique
    # has at most one profile with d multiple fibres: its support must be
    # exactly one D+s, and two distinct such supports are incompatible.
    heavy = [p for i in bits(allowed) for p in groups[keys[i]] if p.count(3) == d]
    assert len(heavy) == 7
    assert all(not (adj[keys.index(signature(p))] >> keys.index(signature(q)) & 1)
               for i, p in enumerate(heavy) for q in heavy[:i])
    assert all(sum(a != 0 for a in p) <= d+1 for ps in groups.values() for p in ps)
    # With a=m-1, b=2^m-m-1, each remaining profile weighs <= a^2*b^(d-1).
    # b/a^2 increases for m>=4 since b more than doubles.
    assert 2**21-22 > raw * 20**2
    print("m >= 21: noncanonical upper b^d +", raw,
          "* (m-1)^2 * b^(d-1) < 2*b^d; canonical attained", flush=True)

for D, e in [((0, 1, 3), 2), ((2, 4, 5), 6), ((0, 1, 2, 4), 3)]:
    experiment(D, e)
```
