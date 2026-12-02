#!/usr/bin/env python3
"""Gate for results/monochromatic-sublattice-f11 (D. Bhattacharjee, P. Mandal, U. Bhattacharya, arXiv:2610.02833v1,
Question 9.3, second question: is f(n) = ceil((n+1)/2) for every n?).

f(n) = min over 2-colourings of 2^[n] of the largest monochromatic sublattice (a family closed under union and
intersection). Claim: f(11) >= 7 > 6 = ceil(12/2).

The proof has a written part and a computed part (see the README):
  (written) if a colouring of 2^[11] has no monochromatic sublattice with more than 6 members, its colour depends only on
            the size of a set, with exactly 6 red sizes among 0..11;
  (computed, here) each of the C(12,6) = 924 such colourings has a monochromatic sublattice with at least 7 members.
This file checks the computational steps of the written reduction, then the 924 cases twice:
  method 1: Birkhoff search (posets on at most 5 blocks with positive weights and a base) - exhaustive for n <= 11;
  method 2: rings of block sets (families of subsets of k <= 5 blocks containing the empty set and all blocks, closed
            under union and intersection, separating blocks), enumerated by closure and reduced up to relabelling.
Every witness of both methods is rebuilt as an explicit family of subsets of {0..10} and checked directly, by two
separately written certificate checks, for closure under union and intersection, for being monochromatic, and for
having at least 7 members.
Also, by both methods: f(n) = ceil((n+1)/2) for n <= 10 (survivors at n = 3, 5, 7, 9 and 10, monotonicity of f).
Controls: an exhaustive brute force at n = 3 over all 256 colourings and all subfamilies; the n = 5 case by a closed
form. Planted defects included.
Standard library only. Exit 0 only if every check passes.
"""
import sys
import time
from itertools import combinations, permutations
from math import comb

T0 = time.time()
OK = []


def check(name, cond):
    OK.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name + "   [%.1fs]" % (time.time() - T0), flush=True)


def is_sublattice(fam):
    """fam: set of bitmasks. Closed under | and &."""
    return all((a | b) in fam and (a & b) in fam for a in fam for b in fam)


def popcount(x):
    return bin(x).count("1")


# ---------------------------------------------------------------------------------------------------------------
# Part 1. Computational steps of the written reduction
# ---------------------------------------------------------------------------------------------------------------
print("Part 1: the reduction to rank colourings")

# 1a. n = 3, exhaustive: all 2^8 colourings, all 2^8 subfamilies.
n = 3
sets3 = list(range(1 << n))
sublattices3 = []
for F in range(1, 1 << len(sets3)):
    fam = {s for s in sets3 if F >> s & 1}
    if is_sublattice(fam):
        sublattices3.append(F)
best = {}
for col in range(1 << len(sets3)):                   # bit s of col = 1 means set s is red
    blue = ((1 << len(sets3)) - 1) ^ col
    best[col] = max(popcount(F) for F in sublattices3 if (F & ~col) == 0 or (F & ~blue) == 0)
f3 = min(best.values())
minimisers = {c for c in best if best[c] == f3}
rank_balanced = set()
for red_ranks in combinations(range(n + 1), (n + 1) // 2):
    rank_balanced.add(sum(1 << s for s in sets3 if popcount(s) in red_ranks))
print("   n=3: %d sublattices of 2^[3]; f(3) = %d; minimising colourings: %d" % (len(sublattices3), f3, len(minimisers)))
check("n=3 brute force: f(3) = 2 = ceil(4/2)", f3 == 2)
check("n=3 brute force: the colourings with no monochromatic sublattice above 2 are exactly the C(4,2) = 6 "
      "rank colourings with 2 red sizes (the reduction's conclusion, verified exhaustively)", minimisers == rank_balanced)

# 1b. n = 11: maximal chains have 12 = 2h members; swap pairs lie on two maximal chains differing only there.
n, h = 11, 6
FULL = (1 << n) - 1
check("n=11: a maximal chain has n+1 = 12 = 2h members", n + 1 == 2 * h)


def chain_through(lo, mid, hi):
    """A maximal chain of 2^[n] through lo < mid < hi (each step adds one element, in increasing element order)."""
    ch = [0]
    cur = 0
    for target in (lo, mid, hi, FULL):
        for e in range(n):
            if target >> e & 1 and not cur >> e & 1:
                cur |= 1 << e
                ch.append(cur)
        assert cur == target
    return ch


def is_maximal_chain(ch):
    return len(ch) == n + 1 and all(popcount(ch[i]) == i and (ch[i] & ch[i + 1]) == ch[i] for i in range(n))


pairs = 0
good = True
for k in range(1, n):
    for A in (sum(1 << e for e in c) for c in combinations(range(n), k)):
        for out in range(n):
            if not A >> out & 1:
                continue
            for inn in range(n):
                if A >> inn & 1:
                    continue
                A2 = (A & ~(1 << out)) | (1 << inn)
                if A2 < A:
                    continue
                pairs += 1
                lo, hi = A & A2, A | A2
                c1, c2 = chain_through(lo, A, hi), chain_through(lo, A2, hi)
                diff = [i for i in range(n + 1) if c1[i] != c2[i]]
                if not (is_maximal_chain(c1) and is_maximal_chain(c2) and diff == [k]):
                    good = False
check("n=11: for all %d pairs of k-sets with |A sym A'| = 2, maximal chains through A n A', A (resp. A'), A u A' "
      "exist and differ only at rank k" % pairs, good and pairs == sum(comb(n, k) * k * (n - k) for k in range(n + 1)) // 2)


def swap_graph_connected(n, k):
    verts = [sum(1 << e for e in c) for c in combinations(range(n), k)]
    seen = {verts[0]}
    stack = [verts[0]]
    while stack:
        A = stack.pop()
        for out in range(n):
            if A >> out & 1:
                for inn in range(n):
                    if not A >> inn & 1:
                        B = (A & ~(1 << out)) | (1 << inn)
                        if B not in seen:
                            seen.add(B)
                            stack.append(B)
    return len(seen) == len(verts)


check("n=11: for every k, the k-sets are connected by swaps (|A sym A'| = 2)",
      all(swap_graph_connected(n, k) for k in range(n + 1)))
check("a chain is a sublattice (all 24 maximal chains of 2^[4] are closed under union and intersection)", all(
    is_sublattice({0} | {sum(1 << p[j] for j in range(i + 1)) for i in range(4)}) for p in permutations(range(4))))

# ---------------------------------------------------------------------------------------------------------------
# Part 2, method 1: Birkhoff search over posets on blocks
# ---------------------------------------------------------------------------------------------------------------
print("Part 2: the C(12,6) = 924 rank colourings of 2^[11] with 6 red sizes")


def naturally_labelled_posets(k):
    """Posets on 0..k-1 in which i < j whenever i precedes j; pred[j] = bitmask of all elements below j."""
    pairs_ = [(i, j) for j in range(k) for i in range(j)]
    seen = set()
    for bits in range(1 << len(pairs_)):
        pred = [0] * k
        for t, (i, j) in enumerate(pairs_):
            if bits >> t & 1:
                pred[j] |= 1 << i
        if all((pred[i] & ~pred[j]) == 0 for j in range(k) for i in range(j) if pred[j] >> i & 1):
            seen.add(tuple(pred))
    return sorted(seen)


def downsets(k, pred):
    return [S for S in range(1 << k) if all((pred[i] & S) == pred[i] for i in range(k) if S >> i & 1)]


def weight_tuples(k, total):
    if k == 0:
        yield ()
        return
    for w in range(1, total - (k - 1) + 1):
        for r in weight_tuples(k - 1, total - w):
            yield (w,) + r


def birkhoff_table(n, kmax):
    """For every achievable set of member sizes U, the largest sublattice with exactly those sizes, with its data."""
    table = {}
    for k in range(kmax + 1):
        for pred in naturally_labelled_posets(k):
            D = downsets(k, pred)
            for ws in weight_tuples(k, n) if k else [()]:
                sums = [sum(ws[i] for i in range(k) if S >> i & 1) for S in D]
                for base in range(n - sum(ws) + 1):
                    U = frozenset(base + s for s in sums)
                    if table.get(U, (0,))[0] < len(D):
                        table[U] = (len(D), base, ws, pred)
    return table


def realise(n, base, ws, pred):
    """The explicit family: base = {0..base-1}, block i = the next ws[i] elements; members = base u (down-set)."""
    k = len(ws)
    blocks, pos = [], base
    for w in ws:
        blocks.append(sum(1 << e for e in range(pos, pos + w)))
        pos += w
    B = (1 << base) - 1
    fam = set()
    for S in downsets(k, pred):
        X = B
        for i in range(k):
            if S >> i & 1:
                X |= blocks[i]
        fam.add(X)
    assert pos <= n
    return fam


def certify(fam, n, red_ranks, need):
    """Direct check of a witness: subsets of [n], closed under | and &, monochromatic, at least `need` members."""
    sizes = {popcount(X) for X in fam}
    mono = sizes <= set(red_ranks) or not (sizes & set(red_ranks))
    return all(0 <= X < (1 << n) for X in fam) and is_sublattice(fam) and mono and len(fam) >= need


def survivors_method1(n, table, n_red, need):
    big = [(U, sum(1 << r for r in U)) for U, c in table.items() if c[0] >= need]
    full = (1 << (n + 1)) - 1
    surv, cert = [], 0
    for R in combinations(range(n + 1), n_red):
        r = sum(1 << x for x in R)
        b = full ^ r
        hit = next((U for U, u in big if (u & ~r) == 0 or (u & ~b) == 0), None)
        if hit is None:
            surv.append(R)
            continue
        _, base, ws, pred = table[hit]
        cert += certify(realise(n, base, ws, pred), n, R, need)
    return surv, cert


table11 = birkhoff_table(11, 5)
surv11, cert11 = survivors_method1(11, table11, 6, 7)
print("   method 1: %d size-sets with a sublattice of >= 7 members; survivors %d; certified %d"
      % (sum(1 for c in table11.values() if c[0] >= 7), len(surv11), cert11), flush=True)
check("C(12,6) = 924 rank colourings with 6 red sizes among 0..11", comb(12, 6) == 924)
check("method 1: every one of the 924 colourings has a monochromatic sublattice with >= 7 members", not surv11)
check("method 1: all 924 witnesses rebuilt as explicit families of subsets of {0..10} and verified directly "
      "(closed under union and intersection, one colour, >= 7 members)", cert11 == 924)

# ---------------------------------------------------------------------------------------------------------------
# Part 2, method 2: rings of block sets, enumerated by closure (no posets, no down-sets)
# ---------------------------------------------------------------------------------------------------------------
# A sublattice L of 2^[n] with least member B and greatest member T: call two points of T \ B equivalent if every
# member contains both or neither. The classes ("blocks") partition T \ B, every member is B plus a union of blocks,
# and the members, read as sets of blocks, form a family of subsets of the k blocks that contains the empty set and
# all blocks, is closed under union and intersection, and separates blocks. Conversely every such family with block
# sizes w_i >= 1 and a base gives a sublattice. Here all such families for k <= 5 are found by closing families
# under union and intersection, starting from {empty, all}, and reduced up to relabelling of the blocks.


def closure(fam):
    fam = set(fam)
    while True:
        new = {a | b for a in fam for b in fam} | {a & b for a in fam for b in fam}
        if new <= fam:
            return frozenset(fam)
        fam |= new


def rings_of_blocks(k):
    full_k = (1 << k) - 1
    start = closure({0, full_k})
    seen = {start}
    todo = [start]
    while todo:
        fam = todo.pop()
        for s in range(1 << k):
            if s not in fam:
                g = closure(fam | {s})
                if g not in seen:
                    seen.add(g)
                    todo.append(g)
    separating = [f for f in seen if all(any((X >> i & 1) != (X >> j & 1) for X in f)
                                         for i in range(k) for j in range(i + 1, k))]
    canon = set()
    for f in separating:
        best = None
        for p in permutations(range(k)):
            img = tuple(sorted(sum(1 << p[i] for i in range(k) if X >> i & 1) for X in f))
            best = img if best is None or img < best else best
        canon.add(best)
    return len(seen), len(separating), sorted(canon)


def positive_weights(k, total):
    if k == 0:
        yield ()
        return
    for w in range(1, total - (k - 1) + 1):
        for r in positive_weights(k - 1, total - w):
            yield (w,) + r


RINGS = {k: rings_of_blocks(k) for k in range(6)}
print("   method 2: rings on k = 0..5 blocks: all %s, separating %s, up to relabelling %s"
      % ([RINGS[k][0] for k in RINGS], [RINGS[k][1] for k in RINGS], [len(RINGS[k][2]) for k in RINGS]), flush=True)
check("method 2: closed families containing empty and full on k = 1..5 points number 1, 4, 29, 355, 6942 (all "
      "topologies) and separating ones 1, 3, 19, 219, 4231 (T0 topologies, i.e. labelled posets); 1, 2, 5, 16, 63 up "
      "to relabelling", [RINGS[k][0] for k in range(1, 6)] == [1, 4, 29, 355, 6942]
      and [RINGS[k][1] for k in range(1, 6)] == [1, 3, 19, 219, 4231]
      and [len(RINGS[k][2]) for k in range(1, 6)] == [1, 2, 5, 16, 63])


def ring_table(n, kmax, need):
    table = {}
    for k in range(kmax + 1):
        for fam in RINGS[k][2]:
            if len(fam) < need:
                continue
            for t in range(k, n + 1):
                for ws in positive_weights(k, t):
                    sizes = [sum(ws[i] for i in range(k) if X >> i & 1) for X in fam]
                    for base in range(n - t + 1):
                        U = frozenset(base + s for s in sizes)
                        if table.get(U, (0,))[0] < len(fam):
                            table[U] = (len(fam), base, ws, fam)
    return table


def realise2(n, base, ws, fam):
    blocks, pos = [], base
    for w in ws:
        blocks.append(sum(1 << e for e in range(pos, pos + w)))
        pos += w
    assert pos <= n
    out = set()
    for X in fam:
        S = (1 << base) - 1
        for i in range(len(ws)):
            if X >> i & 1:
                S |= blocks[i]
        out.add(S)
    return out


def certify2(fam, n, red_ranks, need):
    """Second, separately written certificate check: the family equals its closure under union and intersection, and
    every member's colour, read from an explicit table of all 2^n subsets, is the same."""
    colour = [popcount(X) in red_ranks for X in range(1 << n)]
    return closure(fam) == frozenset(fam) and len({colour[X] for X in fam}) == 1 and len(fam) >= need


def survivors_method2(n, table, n_red, need, cert=certify2):
    big = [(U, sum(1 << r for r in U)) for U, c in table.items() if c[0] >= need]
    fullr = (1 << (n + 1)) - 1
    surv, ok = [], 0
    for R in combinations(range(n + 1), n_red):
        r = sum(1 << x for x in R)
        hit = next((U for U, u in big if (u & ~r) == 0 or (u & ~(fullr ^ r)) == 0), None)
        if hit is None:
            surv.append(R)
            continue
        _, base, ws, fam = table[hit]
        ok += cert(realise2(n, base, ws, fam), n, set(R), need)
    return surv, ok


rt11 = ring_table(11, 5, 7)
surv2, cert2 = survivors_method2(11, rt11, 6, 7)
print("   method 2: %d size-sets with >= 7 members; survivors %d; certified %d" % (len(rt11), len(surv2), cert2),
      flush=True)
check("method 2: every one of the 924 colourings has a monochromatic sublattice with >= 7 members", not surv2)
check("method 2: all 924 witnesses verified by the second certificate check (closure equals family; colours read "
      "from a table of all 2048 subsets)", cert2 == 924)
_, cross = survivors_method1(11, table11, 6, 7)
s2b, cross2 = survivors_method2(11, rt11, 6, 7, cert=lambda fam, n, R, need: certify(fam, n, tuple(R), need))
check("cross-check: method 2's 924 witnesses also pass method 1's certificate check", cross2 == 924 and not s2b)
check("cross-check: both methods find the same size-sets with at least 7 members",
      {U for U, c in table11.items() if c[0] >= 7} == set(rt11))

# ---------------------------------------------------------------------------------------------------------------
# Small n, both methods: f(n) = ceil((n+1)/2) for n <= 10
# ---------------------------------------------------------------------------------------------------------------
print("Small n, both methods (exhaustive: a monochromatic sublattice inside r sizes has at most r - 1 blocks)")
counts1, counts2 = {}, {}
for nn in (3, 5, 7, 9):
    hh = (nn + 1) // 2
    counts1[nn] = len(survivors_method1(nn, birkhoff_table(nn, hh - 1), hh, hh + 1)[0])
    counts2[nn] = len(survivors_method2(nn, ring_table(nn, hh - 1, hh + 1), hh, hh + 1)[0])
print("   rank colourings with h red sizes and no monochromatic sublattice above h: method 1", counts1, " method 2",
      counts2, flush=True)
check("odd n = 3, 5, 7, 9: some balanced rank colouring has no monochromatic sublattice above h (6, 12, 18, 12 of "
      "them, both methods), so f(n) = h there; the search does not always succeed", counts1 == counts2 ==
      {3: 6, 5: 12, 7: 18, 9: 12})
s10a, s10b = [], []
t10a, t10b = birkhoff_table(10, 5), ring_table(10, 5, 7)
for nred in (5, 6):
    s10a += survivors_method1(10, t10a, nred, 7)[0]
    s10b += survivors_method2(10, t10b, nred, 7)[0]
print("   n=10 rank colourings with no monochromatic sublattice of >= 7 members: %d and %d, e.g. red sizes %s"
      % (len(s10a), len(s10b), s10a[:1]), flush=True)
check("n=10: some rank colouring has no monochromatic sublattice with 7 members (both methods agree), so f(10) <= 6",
      len(s10a) > 0 and sorted(s10a) == sorted(s10b))


def squares_n5(red):
    """Closed form at n = 5, h = 3: a sublattice with >= 4 members contains one with exactly 4 (a chain of 4 or a
    square B, B+S, B+T, B+S+T). Sizes b, b+s, b+t, b+s+t with s, t >= 1."""
    cols = [set(red), set(range(6)) - set(red)]
    for c in cols:
        if len(c) >= 4:
            return True
        for b in range(6):
            for s_ in range(1, 6):
                for t in range(1, 6):
                    if b + s_ + t <= 5 and {b, b + s_, b + t, b + s_ + t} <= c:
                        return True
    return False


s5_closed = [R for R in combinations(range(6), 3) if not squares_n5(R)]
s5_birk, _ = survivors_method1(5, birkhoff_table(5, 2), 3, 4)
check("n=5: the closed form and the Birkhoff search find the same 12 surviving rank colourings",
      sorted(s5_closed) == sorted(s5_birk) and len(s5_closed) == 12)

# ---------------------------------------------------------------------------------------------------------------
# Planted defects
# ---------------------------------------------------------------------------------------------------------------
R0 = tuple(range(0, 12, 2))
_, base, ws, pred = table11[next(U for U, c in table11.items() if c[0] >= 7 and set(U) <= set(R0))]
fam = realise(11, base, ws, pred)
broken = set(fam)
mid = sorted(fam, key=popcount)[len(fam) // 2]
broken.discard(mid)
check("planted: removing one member from a witness breaks closure (rejected)", not certify(broken, 11, R0, 6))
fam_sizes = sorted({popcount(X) for X in fam})
R1 = tuple(sorted(fam_sizes[1:] + [r for r in range(12) if r not in fam_sizes][:6 - len(fam_sizes) + 1]))
check("planted: the same witness is rejected for a colouring %s that splits its sizes %s" % (R1, fam_sizes),
      len(R1) == 6 and fam_sizes[0] not in R1 and certify(fam, 11, R0, 7) and not certify(fam, 11, R1, 7))
# a non-rank colouring: flip one 5-set in a balanced rank colouring; some maximal chain then has 7 sets of one colour
red_sizes = {0, 2, 4, 6, 8, 10}
flipped = 0b11111                                      # the set {0,1,2,3,4}, size 5 (blue under red_sizes)


def colour(X):
    return (popcount(X) in red_sizes) != (X == flipped)


ch = chain_through(0, flipped, FULL)
reds = [X for X in ch if colour(X)]
check("planted: flipping one 5-set gives a maximal chain with 7 red sets, a monochromatic sublattice of 7",
      len(reds) == 7 and is_sublattice(set(reds)))

print()
print("%d of %d checks passed" % (sum(OK), len(OK)))
if all(OK):
    print("ALL CHECKS PASSED")
sys.exit(0 if all(OK) else 1)
