# Exactness checks added to makeG (override): the stored function must be linear between consecutive breakpoints
# (midpoint test; for a convex function this proves linearity on the segment) and constant after the last one.
# Since candidate budgets only decide WHERE the function is sampled, a missed breakpoint would make the stored chord lie
# above the true convex function; these checks exclude that. A sampled brute-force check validates evalG's binary search.
CNT = [0]; NCHK = [0]; NBR = [0]; NFAIL = [0]
SH = (0, 1); BR = 40; RAISE = True

def evalG_brute(b, F1, F0, q):
    lo = max(Fr(0), F1.xs[0] - b + 1); hi = min(Fr(1), b - F0.xs[0])
    ps = {lo, hi}
    for be in F1.xs:
        p = be - b + 1
        if lo < p < hi: ps.add(p)
    for be in F0.xs:
        p = b - be
        if lo < p < hi: ps.add(p)
    return min(q * (1 - p) + (1 - q) * p + q * F1(b - 1 + p) + (1 - q) * F0(b - p) for p in ps)

def makeG(F1, F0, q):
    bmin, C = candG(F1, F0, q)
    G = prune(C, [evalG(b, F1, F0, q)[0] for b in C])
    CNT[0] += 1
    if CNT[0] % SH[1] == SH[0]:
        xs, ys = G.xs, G.ys
        assert xs[0] == bmin
        bad = 0
        for i in range(len(xs) - 1):
            if evalG((xs[i] + xs[i + 1]) / 2, F1, F0, q)[0] != (ys[i] + ys[i + 1]) / 2: bad += 1
        if evalG(xs[-1] + 1, F1, F0, q)[0] != ys[-1]: bad += 1
        NCHK[0] += len(xs)
        if bad:
            NFAIL[0] += bad
            if RAISE: raise AssertionError("makeG not exact: %d segments" % bad)
        if (CNT[0] // SH[1]) % BR == 0:
            pts = list(xs) + [(xs[i] + xs[i + 1]) / 2 for i in range(len(xs) - 1)]
            for b in pts:
                assert evalG(b, F1, F0, q)[0] == evalG_brute(b, F1, F0, q), "evalG vs brute"
                NBR[0] += 1
    return G
