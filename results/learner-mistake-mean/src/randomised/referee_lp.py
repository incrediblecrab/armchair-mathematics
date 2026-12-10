# Referee script A: literal LP, one variable per (ordered labelled history, next point), one constraint per
# (target, order) stream, at budget B = R(m+1); then an EXACT lower bound from the LP's path duals by weak duality:
# for any weights w >= 0 on streams and any learner with every stream loss <= B,
#   sum_s loss_s >= sum_s (1+w_s) loss_s - B sum_s w_s = sum_v [W_v1 (1-p_v) + W_v0 p_v] - B sum w >= sum_v min(W_v0, W_v1) - B sum w,
# where W_vy = sum of (1+w_s) over streams s through variable v with label y. Exact in Fractions for whatever w the solver returns.
# Owes nothing to the (state, budget) recursion.
import sys, time, itertools
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
T0 = time.time()

MS = [1, 2, 3, 4, 5, 6]      # @@MS
METHOD = "highs"             # @@METHOD
LP_TIME = 200.0              # @@LPTIME
KK = 720720 * 2 ** 30      # stream weights are rounded to multiples of 1/KK (any w >= 0 gives a valid bound)

def targets(m):
    T = [tuple([0] * m)]
    for a in range(m):
        for b in range(a, m):
            T.append(tuple(1 if a <= x <= b else 0 for x in range(m)))
    return T

def R(l):
    if l == 1: return Fr(0)
    return 1 - Fr(2, 2 ** l) + (R(l // 2) + R(l - l // 2)) / 2

def natural(m, labs, x):
    pos = [i for i in range(m) if labs[i] == 1]
    if not pos: return 0
    lo, hi = pos[0], pos[-1]
    if lo <= x <= hi: return 1
    if x < lo:
        cands = [a for a in range(0, lo + 1) if all(labs[n] != 0 for n in range(a, lo + 1))]
        inside = [a for a in cands if a <= x]
    else:
        cands = [b for b in range(hi, m) if all(labs[n] != 0 for n in range(hi, b + 1))]
        inside = [b for b in cands if b >= x]
    return 1 if 2 * len(inside) > len(cands) else 0

def P(s):
    a, b = s.split("/") if "/" in s else (s, "1")
    return Fr(int(a), int(b))
CL_NAT = {1: "1/2", 2: "1", 3: "4/3", 4: "52/33", 5: "141/80", 6: "316/165", 7: "6224/3045"}
CL_MIN = {1: "1/2", 2: "1", 3: "11/8", 4: "145/88", 5: "933/512", 6: "125671/63360", 7: "2466391/1169280"}

def build(m):
    T = targets(m); var = {}; paths = []; nat_tot = 0
    for t in T:
        for sig in itertools.permutations(range(m)):
            hist = (); row = []; labs = [None] * m
            for x in sig:
                key = (hist, x)
                i = var.get(key)
                if i is None:
                    i = len(var); var[key] = i
                row.append((i, t[x]))
                nat_tot += natural(m, labs, x) != t[x]
                labs[x] = t[x]
                hist = hist + ((x, t[x]),)
            paths.append(row)
    return T, var, paths, nat_tot

def exact_lb(paths, nvar, w, B):
    """w: integer weights in units of 1/KK. Returns (KK * sum_v min(W_v0, W_v1), KK * sum w) as integers."""
    W0 = [0] * nvar; W1 = [0] * nvar
    for row, ws in zip(paths, w):
        c = KK + ws
        for v, y in row:
            if y: W1[v] += c
            else: W0[v] += c
    return sum(min(a, b) for a, b in zip(W0, W1)), sum(w)

for m in MS:
    T, var, paths, nat_tot = build(m)
    n = len(var); NP = len(paths)
    nat = Fr(nat_tot, NP)
    B = R(m + 1)
    print("m=%d variables=%d streams=%d  natural mean (own brute force)=%s  claimed=%s equal=%s  B=R(m+1)=%s  t=%.1f" % (
        m, n, NP, nat, CL_NAT[m], nat == P(CL_NAT[m]), B, time.time() - T0), flush=True)
    # labels seen at each variable; a variable seen with one label only is forced (predicting that label costs 0 on every stream)
    seen = [0] * n
    for row in paths:
        for v, y in row: seen[v] |= (2 if y else 1)
    free = [v for v in range(n) if seen[v] == 3]
    col = {v: j for j, v in enumerate(free)}
    nf = len(free)
    rows, cols, vals, rhs = [], [], [], []
    c = np.zeros(nf); const = 0.0
    live = []      # LP row -> stream index
    for s, row in enumerate(paths):
        ones = 0; used = False; r = len(live)
        for v, y in row:
            j = col.get(v)
            if j is None: continue
            used = True
            rows.append(r); cols.append(j); vals.append(-1.0 if y else 1.0)
            if y: ones += 1; c[j] -= 1
            else: c[j] += 1
        const += ones
        if used:
            live.append(s); rhs.append(float(B) - ones)
    A = coo_matrix((vals, (rows, cols)), shape=(len(live), nf)).tocsr()
    print("   LP: %d free variables (forced ones fixed at their label), %d rows, %d nonzeros  t=%.1f" % (nf, len(live), A.nnz, time.time() - T0), flush=True)
    if m <= 6:
        # the game value itself: minimise the budget
        A2 = coo_matrix((vals + [-1.0] * len(live), (rows + list(range(len(live))), cols + [nf] * len(live))), shape=(len(live), nf + 1)).tocsr()
        cc = np.zeros(nf + 1); cc[nf] = 1
        r2 = linprog(cc, A_ub=A2, b_ub=[x - float(B) for x in rhs], bounds=[(0, 1)] * nf + [(0, None)], method="highs")
        print("   LP game value (min worst case) = %.9f  vs R(m+1) = %.9f  agree=%s" % (r2.fun, float(B), abs(r2.fun - float(B)) < 1e-7), flush=True)
    res = linprog(c, A_ub=A, b_ub=rhs, bounds=[(0, 1)] * nf, method=METHOD, options={"time_limit": LP_TIME})
    print("   solver status=%s message=%s  t=%.1f" % (res.status, res.message, time.time() - T0), flush=True)
    if res.x is None or res.status != 0:
        print("   LP NOT SOLVED for m=%d" % m, flush=True)
        continue
    lpmean = (res.fun + const) / NP
    cl = P(CL_MIN[m])
    print("   LP least mean at B = %.9f  vs author's %s = %.9f  agree(1e-7)=%s" % (lpmean, cl, float(cl), abs(lpmean - float(cl)) < 1e-7), flush=True)
    marg = res.ineqlin.marginals
    w = [0] * NP
    for r, s in enumerate(live):
        x = -float(marg[r])
        if x > 1e-12: w[s] = int(round(x * KK))
    Dk, sw = exact_lb(paths, n, w, B)
    D = Fr(Dk, KK); w = [Fr(x, KK) for x in w] if m <= 4 else w
    swf = Fr(sw, KK)
    lb = D - B * swf
    lbmean = lb / NP
    print("   EXACT dual bound: sum w = %.6f (%d streams with weight)  D = %.6f  lower bound on the mean = %s = %.9f" % (
        float(swf), sum(1 for x in w if x > 0), float(D), lbmean if m <= 5 else "(exact fraction)", float(lbmean)), flush=True)
    print("   EXACT: lower bound > natural mean: %s (margin %.9f);  author's least mean - lower bound = %.3e (must be >= 0: %s)" % (
        lbmean > nat, float(lbmean - nat), float(cl - lbmean), cl >= lbmean), flush=True)
    if m == 3:
        # item (4): the six streams of the hand argument, and the equalising learner
        six = {((1, 0, 0), (0, 1, 2)), ((1, 0, 0), (1, 0, 2)), ((1, 1, 1), (0, 2, 1)), ((1, 1, 1), (2, 0, 1)), ((0, 0, 1), (1, 2, 0)), ((0, 0, 1), (2, 1, 0))}
        streams = [(t, sig) for t in T for sig in itertools.permutations(range(m))]
        w6 = [KK if s in six else 0 for s in streams]
        D6k, sw6 = exact_lb(paths, n, w6, B)
        D6 = Fr(D6k, KK); lb6 = D6 - B * Fr(sw6, KK)
        print("   m=3 hand argument: six streams, D = %s (claimed 66), bound on total = %s (claimed 231/4 = 42*11/8: %s)" % (D6, lb6, lb6 == Fr(231, 4) == 42 * Fr(11, 8)))
        from functools import lru_cache
        @lru_cache(maxsize=None)
        def Vvs(H):
            best = Fr(0)
            for x in range(m):
                H1 = frozenset(t for t in H if t[x]); H0 = H - H1
                if H1 and H0:
                    a, b = Vvs(H1), Vvs(H0)
                    ps = [Fr(0), Fr(1)] + ([(1 + a - b) / 2] if 0 <= (1 + a - b) / 2 <= 1 else [])
                    best = max(best, min(max(1 - p + a, p + b) for p in ps))
            return best
        def eq(H, x):
            H1 = frozenset(t for t in H if t[x]); H0 = H - H1
            if not H1: return Fr(0)
            if not H0: return Fr(1)
            return max(Fr(0), min(Fr(1), (1 + Vvs(H1) - Vvs(H0)) / 2))
        losses = set(); first = {}
        for t, sig in streams:
            H = frozenset(T); L = Fr(0)
            for i, x in enumerate(sig):
                p = eq(H, x)
                if i == 0: first[x] = p
                L += abs(p - t[x]); H = frozenset(u for u in H if u[x] == t[x])
            losses.add(L)
        print("   m=3 equalising learner: game value %s, first predictions %s, set of losses over the 42 streams = %s" % (Vvs(frozenset(T)), first, losses))
    print("   done m=%d t=%.1f" % (m, time.time() - T0), flush=True)
print("END t=%.1f" % (time.time() - T0))
