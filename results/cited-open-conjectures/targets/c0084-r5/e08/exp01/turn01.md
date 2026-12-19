```python
from collections import Counter
from functools import lru_cache
from itertools import combinations

def experiment(n):
    cuts = (2, 4, 6)
    identity = tuple(range(1, n + 1))
    m = n * (n - 1)
    pairs = tuple(combinations(range(n), 2))
    # (p,q,c) denotes the left reflection with normal e_p - c*e_q.
    T = tuple((i + 1, j + 1, c) for i, j in pairs for c in (1, -1))
    omega = tuple(frozenset(identity[:k]) for k in cuts)

    def act(t, z):
        p, q, c = t
        h = abs(z)
        if h != p and h != q:
            return z
        return (1 if z > 0 else -1) * c * (q if h == p else p)

    moves = []
    for F in omega:
        D = {}
        for t in T:
            G = frozenset(act(t, z) for z in F)
            if G != F:
                assert G not in D
                D[G] = t
        moves.append(D)

    def key(z):
        return z if z > 0 else 2*n + 1 + z

    def minimal(v):
        return (all(key(v[i]) < key(v[i+1]) for i in range(n-1)
                    if i+1 not in cuts)
                and key(v[-2]) < key(-v[-1]))

    def lift(F, G, H):
        head = tuple(z for B in (F, G-F, H-G) for z in sorted(B, key=key))
        tail = sorted(set(identity) - {abs(z) for z in H})
        if sum(z < 0 for z in head) % 2:
            tail[-1] *= -1
        return head + tuple(tail)

    @lru_cache(maxsize=32768)
    def length(v):
        return sum(1 if abs(v[i]) > abs(v[j]) else 2*int(v[i] < 0)
                   for i, j in pairs)

    def in_interval(v):
        # a <= v iff every cut occurs in the support of v.
        return all(frozenset(v[:k]) != F for k, F in zip(cuts, omega))

    @lru_cache(maxsize=32768)
    def escapes(v):
        E = set()
        for k, F, D in zip(cuts, omega, moves):
            G = frozenset(v[:k])
            if G == F:
                return None
            if G in D:
                E.add(D[G])
        return tuple(sorted(E))

    def downward(u):
        # Enumerate right products, returning their actual left labels.
        for i, j in pairs:
            z, h = u[i], u[j]
            for c in (1, -1):
                negative = z < 0 if abs(z) < abs(h) else c*h > 0
                if negative:
                    v = list(u)
                    v[i], v[j] = c*h, c*z
                    p, q = sorted((abs(z), abs(h)))
                    yield (p, q, c if z*h > 0 else -c), tuple(v)

    zero = set()
    for H, t6 in moves[2].items():
        for G, t4 in moves[1].items():
            if not G < H or t4 == t6:
                continue
            for F, t2 in moves[0].items():
                if F < G and t2 not in (t4, t6):
                    u = lift(F, G, H)
                    assert minimal(u) and escapes(u) == tuple(sorted((t2,t4,t6)))
                    assert u not in zero
                    zero.add(u)

    # In the reversed interval, propagate witness existence up the graded
    # Bruhat order of minimal lifts, independently of the neighbor test.
    via = {}
    survivor_hist = Counter()
    cover_hist = Counter()
    sample = failure = best = None
    for u in sorted(zero, key=lambda v: (length(v), v)):
        L = length(u)
        all_pos = eligible_pos = positive_covers = 0
        pred = None
        for t, v in downward(u):
            E = escapes(v)
            if E is None:
                continue
            positive = len(E) < 3
            all_pos += positive
            if not minimal(v):
                continue
            eligible_pos += positive
            assert length(v) < L and (positive or v in zero)
            if length(v) == L-1:
                positive_covers += positive
                if pred is None and (positive or v in via):
                    pred = v
        if pred is not None:
            via[u] = pred
        # Independent check against ordinary finite-type Lookup, without
        # using it to decide which bases have an interval witness.
        assert bool(all_pos) == (u in via), (n, u, all_pos, pred)
        if u not in via:
            continue
        survivor_hist[eligible_pos] += 1
        cover_hist[positive_covers] += 1
        if eligible_pos == 0 and failure is None:
            failure = u
        score = (-eligible_pos, all_pos, -L)
        if best is None or score > best:
            best, sample = score, u

    print(f"D{n}: length(w)={m-3}; zero bases={len(zero)}; "
          f"decisive={len(via)}; no witness={len(zero)-len(via)}")
    print("positive eligible product count -> decisive bases:", sorted(survivor_hist.items()))
    print("positive eligible cover count -> decisive bases:", sorted(cover_hist.items()))

    u = failure if failure is not None else sample
    if u is None:
        return
    print("COUNTEREXAMPLE" if failure is not None else "Closest miss (fewest survivors, then most positive products)")
    chain = [u]
    while chain[-1] in via:
        chain.append(via[chain[-1]])
    b = chain[-1]
    assert len(escapes(b)) < 3
    a = list(identity)
    for k in cuts:
        a[k-1], a[k] = a[k], a[k-1]
    a = tuple(a)
    neg = lambda v: tuple(-z for z in v)

    def word(v):
        stripped = []
        while v != identity:
            h = list(v)
            for i in range(n-1):
                if key(v[i]) > key(v[i+1]):
                    h[i], h[i+1] = v[i+1], v[i]
                    stripped.append(i+1)
                    break
            else:
                assert key(v[-2]) > key(-v[-1])
                h[-2], h[-1] = -v[-1], -v[-2]
                stripped.append(n)
            v = tuple(h)
        return tuple(reversed(stripped))

    def direct(v):
        # Scan all n(n-1) left reflections, without the move dictionaries.
        E = tuple(sorted(t for t in T
                         if not in_interval(tuple(act(t,z) for z in v))))
        assert E == escapes(v)
        return m-len(E), E

    for name, v in (("x",u), ("w",a), ("witness",b)):
        rw = word(neg(v))
        assert len(rw) == length(neg(v))
        print(name, "window", neg(v), "length", len(rw), "(degree, escapes)", direct(v))
        if failure is not None:
            print(name, "reduced word", rw)
    print("minimal lifts on witness cover chain:", chain)
    eligible = []
    full_pos = Counter()
    for t, v in downward(u):
        if not in_interval(v):
            continue
        d, E = direct(v)
        if d > m-3:
            full_pos[(d, minimal(v))] += 1
        if minimal(v):
            eligible.append((t, length(u)-length(v), d, E))
    print("all positive products by (degree, eligible):", sorted(full_pos.items()))
    print("complete eligible list (left label, length gain, degree, escapes):", sorted(eligible))

for n in (8, 10):
    experiment(n)
```
