```python
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

def build(n):
    T = 1
    nv = 1
    cnf = [[T]]

    def new():
        nonlocal nv
        nv += 1
        return nv

    @lru_cache(None)
    def both(p, q):
        if p == -T or q == -T or p == -q:
            return -T
        if p == T or p == q:
            return q
        if q == T:
            return p
        s = new()
        cnf.extend(([-s, p], [-s, q], [s, -p, -q]))
        return s

    @lru_cache(None)
    def xor(p, q):
        if p == q:
            return -T
        if p == -q:
            return T
        if abs(p) == T:
            return -q if p == T else q
        if abs(q) == T:
            return -p if q == T else p
        s = new()
        cnf.extend(([p, q, -s], [-p, -q, -s], [p, -q, s], [-p, q, s]))
        return s

    def mux(c, y, z):
        if c == T or y == z:
            return y
        if c == -T:
            return z
        s = new()
        cnf.extend(([-c, -y, s], [-c, y, -s], [c, -z, s], [c, z, -s]))
        return s

    def equalities(r, t):
        eq = [-xor(p, q) for p, q in zip(r, t)]
        pref = [T]
        for e in eq:
            pref.append(both(pref[-1], e))
        return eq, pref

    def ordered(p, q, strict=False):
        eq, pref = equalities(p, q)
        for h, x, y in zip(pref, p, q):
            cnf.append([-h, -x, y])
        if strict:
            cnf.append([-pref[-1]])
        return eq

    def canonical():
        t = [new() for _ in range(n)]
        w = [t[0]] + [xor(t[j-1], t[j]) for j in range(1, n)]
        # A nonconstant first word starts at the beginning of a longest
        # cyclic run of zeros: it starts in 0 and ends in 1.
        cnf.extend(([-w[0]], [w[-1]]))
        rr = [t]
        for k in range(1, n):
            v = w[k:] + w[:k]
            r = [v[0]]
            for d in v[1:]:
                r.append(xor(r[-1], d))
            ordered(t, r)
            rr.append(r)
        return t, w, rr

    a, A, rr = canonical()
    b, B, _ = canonical()
    common = ordered(a, b, strict=True)

    # A flip at rotated position j leaves r[:j] alone and complements
    # r[j:]. Produce all n suffix comparisons in one backward pass.
    def flipped_suffix_le(eq, t):
        c = T
        result = [None] * n
        for j in reversed(range(n)):
            c = mux(eq[j], t[j], c)
            result[j] = c
        return result

    low = [new() for _ in range(n)]
    witnesses = [[] for _ in range(n)]
    for k, r in enumerate(rr):
        ea, pa = equalities(r, a)
        eb, pb = equalities(r, b)
        sa = flipped_suffix_le(ea, a)
        sb = flipped_suffix_le(eb, b)
        raw_le_b = T
        for j in reversed(range(n)):
            raw_le_b = mux(eb[j], raw_le_b, b[j])

        for j in range(n):
            i = (j + k) % n  # original flipped position, MSB first
            # r >= a by canonicity, so a smaller unequal prefix is
            # impossible. This is exactly [rank(rotated flip) <= a].
            witnesses[i].append(both(pa[j], sa[j]))
            # Unless low[i] holds, this rotated flip must rank above b.
            # On unequal prefixes its comparison agrees with raw r's.
            cnf.extend(([low[i], pb[j], -raw_le_b],
                        [low[i], -pb[j], -sb[j]]))

    for i in range(n):
        cnf.append([-low[i]] + witnesses[i])

    # Necessary, redundant constraint: B itself cannot be a neighbor.
    for k in range(n):
        diff = [xor(A[j], B[(j+k) % n]) for j in range(n)]
        for j in range(n):
            cnf.append(diff[:j] + diff[j+1:])

    return a, b, common, nv, cnf

def digits(t, v):
    return [p if t >> (len(v)-1-j) & 1 else -p for j, p in enumerate(v)]

def timed(solver, assumptions, seconds):
    timer = Timer(seconds, solver.interrupt)
    timer.daemon = True
    start = monotonic()
    timer.start()
    try:
        answer = solver.solve_limited(assumptions=assumptions, expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        solver.clear_interrupt()
    return answer, round(monotonic()-start, 2)

def independent(n, a, b):
    mask = (1 << n)-1
    def ranks(w):
        out = []
        for _ in range(n):
            p = 0
            for j in reversed(range(n)):
                p = (p << 1) | ((p ^ (w >> j)) & 1)
            out.append(p)
            w = ((w << 1) & mask) | (w >> (n-1))
        return out
    A, B = a ^ (a >> 1), b ^ (b >> 1)
    ra, rb = ranks(A), ranks(B)
    nb = [min(ranks(A ^ (1 << j))) for j in reversed(range(n))]
    assert 0 < A < mask and 0 < B < mask and a < b
    assert min(ra) == a and min(rb) == b and all(t <= a or b < t for t in nb)
    return ra, rb, nb

for n in (7, 8, 41):
    a, b, common, nv, cnf = build(n)
    with Solver(name="g4", bootstrap_with=cnf) as solver:
        if n == 7:
            assert solver.solve() is False
            print("encoding control: unrestricted n=7 UNSAT", flush=True)
            continue
        if n == 8:
            assert solver.solve(assumptions=digits(30, a) + digits(34, b))
            independent(8, 30, 34)
            print("encoding control: n=8 a=30,b=34 SAT", flush=True)
            continue

        print("unrestricted n=41 encoding:", nv, "variables,", len(cnf), "clauses", flush=True)
        queries = [("unrestricted", [], 35)]
        # Each slice still quantifies over both A and B, not a sample.
        queries += [(f"a < 2^{n-z}", [-p for p in a[:z]], sec)
                    for z, sec in ((24, 18), (18, 23), (12, 27))]
        queries += [(f"a,b in same aligned block of {1<<d} ranks", common[:n-d], sec)
                    for d, sec in ((3, 18), (5, 23), (8, 27), (12, 27))]
        queries.append(("unrestricted after slices", [], 40))
        for label, assumptions, seconds in queries:
            ans, elapsed = timed(solver, assumptions, seconds)
            print(label, {True:"SAT", False:"UNSAT", None:"UNKNOWN"}[ans],
                  "seconds", elapsed, flush=True)
            if ans is True:
                positive = set(solver.get_model())
                read = lambda v: sum((p in positive) << (n-1-j) for j,p in enumerate(v))
                aa, bb = read(a), read(b)
                independent(n, aa, bb)
                print("independently checked witness ranks a,b =", aa, bb, flush=True)
                # With A fixed, the least possible B is its actual successor.
                fixed = digits(aa, a)
                best = []
                for p in b:
                    best.append(-p if solver.solve(assumptions=fixed+best+[-p]) else p)
                ss = sum((p > 0) << (n-1-j) for j,p in enumerate(best))
                ra, rs, nb = independent(n, aa, ss)
                A, S = aa ^ (aa >> 1), ss ^ (ss >> 1)
                dist = min((A ^ (r ^ (r >> 1))).bit_count() for r in rs)
                print("A,S =", format(A,"041b"), format(S,"041b"), "a,s =", aa,ss)
                print("rotation ranks A,S =", ra, rs)
                print("neighbor first ranks (MSB flip first) =", nb)
                print("minimum rotational distance =", dist, flush=True)
                break
            if ans is False:
                core = solver.get_core() or []
                if not core:
                    print("unrestricted formula UNSAT", flush=True)
                    break
                print("sufficient assumption indices in slice (0-based):",
                      [j for j,p in enumerate(assumptions) if p in core], flush=True)
```
