# Referee script B: independent exact recursion for the least mean of a randomised learner for Int_m
# subject to worst-case expected loss <= b. Written without the author's core.py.
# Differences from the author's code:
#  - states are generic: a version space restricted to its uncertain points (bit patterns), computed by
#    brute force from the explicit class; no gap-multiset / (kL,kR) formulae, no multiplicities, posterior by counting;
#  - per-point function G(b) = min_p h(b,p): h is jointly convex piecewise linear in (b,p), linear on the cells of the
#    arrangement of the lines b-1+p = u_i, b-p = v_j, p = 0, p = 1, so every breakpoint of G is the b-coordinate of a
#    vertex: (u_i+v_j+1)/2, u_i, u_i+1, v_j, v_j+1 (all pairs; no staircase).
#  - MODE "brute": G evaluated at every candidate, minimum over every p-kink.
#    MODE "fast": chord test over the same complete candidate set (convexity in b), bisection over p-kinks (convexity in p).
import sys, time
from fractions import Fraction as Fr
from functools import lru_cache
from bisect import bisect_right
from math import lcm
from itertools import permutations
sys.setrecursionlimit(100000)
T0 = time.time()

MS = [1, 2, 3, 4, 5, 6, 7]      # @@MS
MODE = "both"                   # @@MODE  brute | fast | both (both: assert brute == fast for every G)
SYM = True                      # @@SYM  canonical key up to a permutation of points (blocks sorted, each block possibly mirrored)
NAT_DP_MAX = 9                  # @@NATDP
NAT_BRUTE_MAX = 6               # @@NATBRUTE
TLIMIT = 265.0

class Timeout(Exception):
    pass

def targets(m):
    T = [0]
    for a in range(m):
        for b in range(a, m):
            T.append(((1 << (b - a + 1)) - 1) << a)
    return T

def rev(k, p):
    v = 0
    for i in range(k):
        if (p >> i) & 1: v |= 1 << (k - 1 - i)
    return v

def canon(k, pats):
    andv = (1 << k) - 1; orv = 0
    for p in pats:
        andv &= p; orv |= p
    unc = orv & ~andv
    idx = [i for i in range(k) if (unc >> i) & 1]
    out = []
    for p in pats:
        v = 0
        for j, i in enumerate(idx):
            if (p >> i) & 1: v |= 1 << j
        out.append(v)
    out.sort()
    assert len(set(out)) == len(out)
    kk = len(idx)
    if not SYM:
        return (kk, tuple(out))
    # Any permutation of the points gives an isomorphic state (same game, same random-order law), so the choice below
    # affects only how many states are stored. Blocks: points joined when some pattern contains both.
    par = list(range(kk))
    def find(a):
        while par[a] != a:
            par[a] = par[par[a]]; a = par[a]
        return a
    low = {}
    for p in out:
        bits = [i for i in range(kk) if (p >> i) & 1]
        for b in bits[1:]:
            ra, rb = find(bits[0]), find(b)
            if ra != rb: par[ra] = rb
    comps = {}
    for i in range(kk): comps.setdefault(find(i), []).append(i)
    sub = {r: [] for r in comps}
    for p in out:
        if p == 0: continue
        bits = [i for i in range(kk) if (p >> i) & 1]
        r = find(bits[0])
        pos = {i: j for j, i in enumerate(comps[r])}
        assert all(b in pos for b in bits)
        v = 0
        for b in bits: v |= 1 << pos[b]
        sub[r].append(v)
    blocks = []
    for r, ids in comps.items():
        sz = len(ids)
        a = tuple(sorted(sub[r])); b = tuple(sorted(rev(sz, p) for p in sub[r]))
        blocks.append((sz, min(a, b)))
    blocks.sort()
    new = [0] if 0 in out else []
    off = 0
    for sz, ps in blocks:
        for p in ps: new.append(p << off)
        off += sz
    assert off == kk and len(new) == len(out) and len(set(new)) == len(new)
    new.sort()
    return (kk, tuple(new))

@lru_cache(maxsize=None)
def children(st):
    """for each uncertain point x: (q = posterior probability of label 1, state after label 1, state after label 0)"""
    k, pats = st
    out = []
    for x in range(k):
        H1 = [p for p in pats if (p >> x) & 1]
        H0 = [p for p in pats if not (p >> x) & 1]
        assert H1 and H0
        out.append((Fr(len(H1), len(pats)), canon(k, H1), canon(k, H0)))
    return out

def minimax(a, b):
    """min over p in [0,1] of max(1 - p + a, p + b), literally: endpoints and the crossing point"""
    ps = [Fr(0), Fr(1)]
    e = (1 + a - b) / 2
    if 0 <= e <= 1: ps.append(e)
    return min(max(1 - p + a, p + b) for p in ps)

@lru_cache(maxsize=None)
def V(st):
    best = Fr(0)
    for q, s1, s0 in children(st):
        best = max(best, minimax(V(s1), V(s0)))
    return best

def ev(f, x):
    xs, ys = f
    if x < xs[0]: raise ValueError("below domain")
    if x >= xs[-1]: return ys[-1]
    i = bisect_right(xs, x) - 1
    x0 = xs[i]
    if x == x0: return ys[i]
    return ys[i] + (ys[i + 1] - ys[i]) * (x - x0) / (xs[i + 1] - x0)

def prune(xs, ys):
    ox, oy = [], []
    for x, y in zip(xs, ys):
        while len(ox) >= 2 and (oy[-1] - oy[-2]) * (x - ox[-1]) == (y - oy[-1]) * (ox[-1] - ox[-2]):
            ox.pop(); oy.pop()
        ox.append(x); oy.append(y)
    while len(ox) >= 2 and oy[-1] == oy[-2]:
        ox.pop(); oy.pop()
    for i in range(len(ox) - 1):
        assert ox[i] < ox[i + 1] and oy[i] > oy[i + 1], "not decreasing"
    for i in range(len(ox) - 2):
        assert (oy[i + 1] - oy[i]) * (ox[i + 2] - ox[i + 1]) < (oy[i + 2] - oy[i + 1]) * (ox[i + 1] - ox[i]), "not convex"
    return (tuple(ox), tuple(oy))

STAT = {"G": 0, "evals": 0, "maxbp": 0, "maxcand": 0}

def G_oracle(b, F1, F0, q, brute):
    lo = max(Fr(0), F1[0][0] - b + 1); hi = min(Fr(1), b - F0[0][0])
    assert lo <= hi
    ks = {lo, hi}
    for u in F1[0]:
        p = u - b + 1
        if lo < p < hi: ks.add(p)
    for v in F0[0]:
        p = b - v
        if lo < p < hi: ks.add(p)
    def h(p):
        STAT["evals"] += 1
        return q * (1 - p + ev(F1, b - 1 + p)) + (1 - q) * (p + ev(F0, b - p))
    if brute:
        return min(h(p) for p in ks)
    ks = sorted(ks)
    memo = {}
    def hh(i):
        if i not in memo: memo[i] = h(ks[i])
        return memo[i]
    a, c = 0, len(ks) - 1
    while a < c:
        mid = (a + c) // 2
        if hh(mid) <= hh(mid + 1): c = mid
        else: a = mid + 1
    return hh(a)

GC = {}
def makeG(F1, F0, q, mode):
    key = (F1, F0, q, mode)
    g = GC.get(key)
    if g is None:
        g = makeG0(F1, F0, q, mode); GC[key] = g
    return g

def makeG0(F1, F0, q, mode):
    if time.time() - T0 > TLIMIT: raise Timeout()
    bmin = minimax(F1[0][0], F0[0][0])
    # the same complete candidate set as before, generated in integer arithmetic over a common denominator 2L
    L = 1
    for x in F1[0]: L = lcm(L, x.denominator)
    for x in F0[0]: L = lcm(L, x.denominator)
    U = [x.numerator * (L // x.denominator) for x in F1[0]]
    W = [x.numerator * (L // x.denominator) for x in F0[0]]
    S = set()
    for u in U:
        S.add(2 * u); S.add(2 * u + 2 * L)          # b = u, b = u + 1
    for w in W:
        S.add(2 * w); S.add(2 * w + 2 * L)          # b = v, b = v + 1
    S.update(u + w + L for u in U for w in W)       # b = (u + v + 1) / 2
    C = {Fr(n, 2 * L) for n in S}
    C.add(bmin)
    C = sorted(c for c in C if c >= bmin)
    STAT["G"] += 1; STAT["maxcand"] = max(STAT["maxcand"], len(C))
    if mode == "brute":
        ys = [G_oracle(b, F1, F0, q, True) for b in C]
        assert G_oracle(C[-1] + 1, F1, F0, q, True) == ys[-1]
        return prune(C, ys)
    vals = {}
    def val(i):
        if i not in vals: vals[i] = G_oracle(C[i], F1, F0, q, False)
        return vals[i]
    keep = {0, len(C) - 1}
    stack = [(0, len(C) - 1)]
    while stack:
        i, j = stack.pop()
        if j - i <= 1: continue
        k = (i + j) // 2
        yi, yj, yk = val(i), val(j), val(k)
        if (yk - yi) * (C[j] - C[i]) == (yj - yi) * (C[k] - C[i]):
            continue    # a convex function that meets its chord at an interior point is linear on the whole interval
        keep.add(k); stack.append((i, k)); stack.append((k, j))
    idx = sorted(keep)
    assert G_oracle(C[-1] + 1, F1, F0, q, False) == val(len(C) - 1)
    return prune([C[i] for i in idx], [val(i) for i in idx])

ZERO = ((Fr(0),), (Fr(0),))

@lru_cache(maxsize=None)
def F(st):
    k, pats = st
    if k == 0: return ZERO
    Gs = []
    for q, s1, s0 in children(st):
        F1, F0 = F(s1), F(s0)
        if MODE == "both":
            g = makeG(F1, F0, q, "brute"); g2 = makeG(F1, F0, q, "fast")
            assert g == g2, "brute and fast disagree"
        else:
            g = makeG(F1, F0, q, MODE)
        Gs.append(g)
    v = V(st)
    B = {v}
    for g in Gs:
        assert g[0][0] <= v
        for x in g[0]:
            if x > v: B.add(x)
    B = sorted(B)
    ys = [sum(ev(g, b) for g in Gs) / k for b in B]
    f = prune(B, ys)
    STAT["maxbp"] = max(STAT["maxbp"], len(f[0]))
    return f

# ---- natural learner, written from the page-21 text ----
def natural(m, labs, x):
    pos = [i for i in range(m) if labs[i] == 1]
    if not pos: return 0
    lo, hi = pos[0], pos[-1]
    if lo <= x <= hi: return 1
    if x < lo:
        # remaining candidates for the left endpoint a: a <= lo and no seen negative in [a, lo]
        cands = [a for a in range(0, lo + 1) if all(labs[n] != 0 for n in range(a, lo + 1))]
        inside = [a for a in cands if a <= x]
    else:
        cands = [b for b in range(hi, m) if all(labs[n] != 0 for n in range(hi, b + 1))]
        inside = [b for b in cands if b >= x]
    return 1 if 2 * len(inside) > len(cands) else 0

def nat_mean_dp(m):
    T = [tuple((t >> i) & 1 for i in range(m)) for t in targets(m)]
    memo = {}
    def E(labs, VS):
        if labs in memo: return memo[labs]
        U = [x for x in range(m) if labs[x] is None]
        if not U: return Fr(0)
        tot = Fr(0)
        for x in U:
            pred = natural(m, labs, x)
            for y in (0, 1):
                VSy = [t for t in VS if t[x] == y]
                if not VSy: continue
                l2 = labs[:x] + (y,) + labs[x + 1:]
                tot += Fr(len(VSy), len(VS)) * ((1 if pred != y else 0) + E(l2, VSy))
        r = tot / len(U)
        memo[labs] = r
        return r
    return E(tuple([None] * m), T)

def nat_mean_brute(m):
    T = [tuple((t >> i) & 1 for i in range(m)) for t in targets(m)]
    tot = 0; n = 0
    for t in T:
        for sig in permutations(range(m)):
            labs = [None] * m
            for x in sig:
                tot += natural(m, labs, x) != t[x]; labs[x] = t[x]
            n += 1
    return Fr(tot, n)

# ---- the paper's closed forms ----
@lru_cache(maxsize=None)
def R(l):
    if l == 1: return Fr(0)
    return 1 - Fr(2, 2 ** l) + (R(l // 2) + R(l - l // 2)) / 2

def lamt(l):
    t = l.bit_length() - 1
    return Fr(t) + Fr(l - 2 ** t, 2 ** t)

def crossing(f, target):
    xs, ys = f
    if ys[0] <= target: return xs[0]
    for i in range(1, len(xs)):
        if ys[i] <= target:
            return xs[i - 1] + (ys[i - 1] - target) * (xs[i] - xs[i - 1]) / (ys[i - 1] - ys[i])
    return None

def P(s):
    a, b = s.split("/") if "/" in s else (s, "1")
    return Fr(int(a), int(b))

# the author's claimed values, parsed from py/out_*.txt (consistent with the RESULT.md table): natural, least mean at RL, b*, least mean at lamt(m+1), unconstrained
CLAIMED = {
    1: ('1/2', '1/2', '1/2', '1/2', '1/2'),
    2: ('1', '1', '1', '1', '1'),
    3: ('4/3', '11/8', '5/3', '9/7', '9/7'),
    4: ('52/33', '145/88', '89/48', '67/44', '50/33'),
    5: ('141/80', '933/512', '160/77', '55/32', '55/32'),
    6: ('316/165', '125671/63360', '167/72', '451/240', '247/132'),
    7: ('6224/3045', '2466391/1169280', '12851/4980', '10487/5220', '6107/3045'),
    8: ('2792/1295', '3332153/1491840', '18491/6615', '227093/106560', '10999/5180'),
    9: ('6535/2898', '34675657/14837760', '1413239/474160', '1244813/556416', '1843/828'),
    10: ('10337/4410', '70550759/29030400', '4673487/1464440', '3947281/1693440', '1706/735'),
    11: ('62548/25795', '15329431441/6112972800', '133999201/40126336', '89628527/37144800', '61986/25795'),
    12: ('684052/273735', '209220864113/80727736320', '262816949/75648288', '43610999/17519040', '905209/364980'),
    13: ('1519987/592020', '5428805054347/2036927692800', '3298284563/913895832', '15271292051/5967561600', '2013199/789360'),
    14: ('139592/53053', '124275274869101/45493655961600', '864906914/231514027', '22967117731/8750851200', '1110281/424424'),
    15: ('14665792/5450445', '5649850476393829/2025326061158400', '122561264027/31712057824', '294887388067/109880971200', '1621442/605605'),
    16: ('16950448/6171165', '1046620926514972531/366902043475968000', '89935924011/22637686756', '27296117968481/9952854912000', '16872916/6171165'),
    17: ('36682029/13103090', '647699845888722509/222581288337408000', '36346037197919/8910226489024', '1689027424333/603790387200', '8598011/3083080'),
    18: ('93826361/32927895', '5800234477626871801/1957703604240384000', '172651364460033/41206674220504', '155652297516347/54623426457600', '1495733009/526846320'),
    19: ('1610057980/555792237', '13496681021266962863/4485640142979072000', '6300724768362631/1467791279784192', '29228979620981093/10084294348128000', '54868329/19001444'),
    20: ('143362732/48729395', '24333121051871644027349/7964583931737538560000', '24133239406529359/5500430341205536', '1312400923247211233/445609656011520000', '428797739/146188185'),
    21: ('916016629/306862920', '569404068737168617404931/183902620452252549120000', '160286073550233455/35884449751783832', '120611430329868193/40349600299008000', '7308250489/2454903360'),
    22: ('5591987572/1847790945', '305471399733012542029776803/97449364430681549045760000', '2824313825785270451/620829334974774592', '3294716995732966091/1086958549797120000', '44624532467/14782327560'),
    23: ('31576090192/10299454165', '7747916907035569042943015849/2444290947983748617994240000', '62379065546057211193/13451055181691404896', '187147661523961660409/60942679710232320000', '94508049784/30898362495'),
    24: ('62525381384/20145286161', '1625461609246436574123592129/505918222687370351738880000', '903562047808532005483/191399269984475348352', '1166830541734881689563/375263167361322240000', '166385771225/53720763096'),
}


# ---- natural learner's mean on the generic states (referee). The natural learner is not a function of the abstract
# state alone (a single gap of length 2 before the first positive and the state (1,1) after it are the same version
# space), so a flag "a positive has been seen" is carried. Before the first positive it predicts 0; afterwards the state
# is a product of the two endpoint chains and "more than half of the remaining candidates for that endpoint put the
# point inside" is q > 1/2.
@lru_cache(maxsize=None)
def natE2(st, post):
    k, pats = st
    if k == 0: return Fr(0)
    tot = Fr(0)
    for q, s1, s0 in children(st):
        pred = (1 if q > Fr(1, 2) else 0) if post else 0
        tot += q * ((1 - pred) + natE2(s1, True)) + (1 - q) * (pred + natE2(s0, post))
    return tot / k

def natE(st):
    return natE2(st, False)

okall = True
for m in range(1, 25):
    v = natE(canon(m, targets(m)))
    c = P(CLAIMED[m][0])
    lit = nat_mean_dp(m) if m <= 11 else None
    ok = (v == c) and (lit is None or lit == v)
    okall = okall and ok
    print("m=%d natural mean (generic states)=%s (%.6f) == author's: %s%s  t=%.1f" % (
        m, v, v, v == c, "" if lit is None else "; == literal page-21 learner, DP over labelled sets: %s" % (lit == v), time.time() - T0), flush=True)
print("NATURAL ALL_OK=%s" % okall)
sys.exit(0)
print("MODE=%s SYM=%s MS=%s" % (MODE, SYM, MS), flush=True)
allok = True
for m in MS:
    try:
        root = canon(m, targets(m))
        assert root[0] == m
        v = V(root)
        f = F(root)
    except Timeout:
        print("m=%d: TIME LIMIT reached, stopping (t=%.1f)" % (m, time.time() - T0), flush=True)
        break
    cn, cmin, cbs, clt, cby = [P(x) for x in CLAIMED[m]]
    natc = cn
    nat = None; src = "claimed value (not recomputed here)"
    if m <= NAT_DP_MAX:
        nat = nat_mean_dp(m); src = "own DP over labelled sets"
        if m <= NAT_BRUTE_MAX:
            nb = nat_mean_brute(m); assert nb == nat, "natural DP vs brute"; src += " = own brute force over all streams"
    natv = nat if nat is not None else natc
    bs = crossing(f, natv)
    lt = lamt(m + 1)
    checks = {
        "RL==R(m+1)": v == R(m + 1),
        "minmean@RL==claimed": f[1][0] == cmin,
        "natural==claimed": natv == natc,
        "bstar==claimed": bs == cbs,
        "@lamt==claimed": ev(f, lt) == clt,
        "unconstrained==claimed": f[1][-1] == cby,
        "domain starts at RL": f[0][0] == v,
    }
    verdict = "YES (some RL-optimal learner has mean <= natural)" if f[1][0] <= natv else "NO (every RL-optimal learner has mean > natural)"
    ok = all(checks.values()); allok = allok and ok
    print("m=%d RL=%s least_mean_at_RL=%s (%.6f) natural=%s (%.6f) [%s] margin=%.6f -> %s" % (
        m, v, f[1][0], f[1][0], natv, natv, src, f[1][0] - natv, verdict))
    print("    at lamt(m+1)=%s: %.6f  bstar=%s (%.6f) bstar>lamt:%s  unconstrained=%s reached at b=%s  root_bps=%d" % (
        lt, ev(f, lt), bs, bs, bs > lt, f[1][-1], f[0][-1], len(f[0])))
    print("    checks: %s  ALL_OK=%s" % (checks, ok))
    print("    states F=%d V=%d  G built=%d  h evals=%d  maxbp=%d maxcand=%d  t=%.1fs" % (
        F.cache_info().currsize, V.cache_info().currsize, STAT["G"], STAT["evals"], STAT["maxbp"], STAT["maxcand"], time.time() - T0), flush=True)
print("OVERALL ALL_OK=%s  t=%.1fs" % (allok, time.time() - T0))
