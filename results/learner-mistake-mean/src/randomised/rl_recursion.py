# Exact DP: minimum mean loss of a randomised learner for Int_m subject to worst-case expected loss <= b.
# Model (Daga-Ramu arXiv:2611.28727v1 Section 9): learner predicts p in [0,1], pays |p-y|; worst case over targets in
# Int_m and point orders; mean over uniform target (incl. empty) and uniform order.
# States: pre (gap multiset, all seen labels negative), post (kL,kR uncertain points left/right of the positives).
import sys, time
from fractions import Fraction as Fr
from functools import lru_cache
from bisect import bisect_right, bisect_left
sys.setrecursionlimit(100000)
T0 = time.time()

class PL:
    """convex piecewise-linear nonincreasing function on [xs[0], inf), constant after xs[-1]"""
    __slots__ = ("xs", "ys")
    def __init__(self, xs, ys):
        self.xs, self.ys = xs, ys
    def __call__(self, x):
        xs = self.xs
        i = bisect_right(xs, x) - 1
        if i < 0:
            raise ValueError("below domain")
        if i == len(xs) - 1:
            return self.ys[-1]
        x0 = xs[i]
        if x == x0:
            return self.ys[i]
        return self.ys[i] + (self.ys[i + 1] - self.ys[i]) * (x - x0) / (xs[i + 1] - x0)

def prune(xs, ys):
    ox, oy = [], []
    for x, y in zip(xs, ys):
        while len(ox) >= 2 and (oy[-1] - oy[-2]) * (x - ox[-1]) == (y - oy[-1]) * (ox[-1] - ox[-2]):
            ox.pop(); oy.pop()
        ox.append(x); oy.append(y)
    while len(ox) >= 2 and oy[-1] == oy[-2]:
        ox.pop(); oy.pop()
    return PL(ox, oy)

def check_convex(f):
    xs, ys = f.xs, f.ys
    for i in range(len(xs) - 1):
        assert xs[i] < xs[i + 1] and ys[i] > ys[i + 1], (xs, ys)
    for i in range(len(xs) - 2):
        assert (ys[i + 1] - ys[i]) * (xs[i + 2] - xs[i + 1]) < (ys[i + 2] - ys[i + 1]) * (xs[i + 1] - xs[i])

def minimax(V1, V0):
    """min over p in [0,1] of max(1-p+V1, p+V0)"""
    if V1 - V0 > 1: return V1
    if V0 - V1 > 1: return V0
    return (1 + V0 + V1) / 2

def evalG(b, F1, F0, q):
    """min over feasible p of q(1-p)+(1-q)p + q F1(b-1+p) + (1-q) F0(b-p); also returns argmin p"""
    lo = max(Fr(0), F1.xs[0] - b + 1); hi = min(Fr(1), b - F0.xs[0])
    assert lo <= hi
    def h(p):
        return q * (1 - p) + (1 - q) * p + q * F1(b - 1 + p) + (1 - q) * F0(b - p)
    best = h(lo); bp = lo
    v = h(hi)
    if v < best: best, bp = v, hi
    xs = F1.xs
    i0 = bisect_right(xs, lo + b - 1); i1 = bisect_left(xs, hi + b - 1) - 1
    if i0 <= i1:
        a, c = i0, i1
        while a < c:
            mid = (a + c) // 2
            if h(xs[mid] - b + 1) <= h(xs[mid + 1] - b + 1): c = mid
            else: a = mid + 1
        v = h(xs[a] - b + 1)
        if v < best: best, bp = v, xs[a] - b + 1
    xs = F0.xs
    j0 = bisect_right(xs, b - hi); j1 = bisect_left(xs, b - lo) - 1
    if j0 <= j1:
        a, c = j0, j1
        while a < c:
            mid = (a + c) // 2
            if h(b - xs[mid]) <= h(b - xs[mid + 1]): c = mid
            else: a = mid + 1
        v = h(b - xs[a])
        if v < best: best, bp = v, b - xs[a]
    return best, bp

def candG(F1, F0, q):
    V1, V0 = F1.xs[0], F0.xs[0]
    bmin = minimax(V1, V0)
    C = set()
    for be in F1.xs: C.add(be); C.add(be + 1)
    for be in F0.xs: C.add(be); C.add(be + 1)
    # staircase vertices of the inf-convolution of A(u)=q(F1(u)-u), B(v)=(1-q)(F0(v)-v)
    n1, n0 = len(F1.xs), len(F0.xs)
    def slA(i):
        if i < n1 - 1: return q * ((F1.ys[i + 1] - F1.ys[i]) / (F1.xs[i + 1] - F1.xs[i]) - 1)
        return -q
    def slB(j):
        if j < n0 - 1: return (1 - q) * ((F0.ys[j + 1] - F0.ys[j]) / (F0.xs[j + 1] - F0.xs[j]) - 1)
        return -(1 - q)
    i = j = 0
    C.add((F1.xs[0] + F0.xs[0] + 1) / 2)
    while i < n1 - 1 or j < n0 - 1:
        if i == n1 - 1:
            if slB(j) < slA(i): j += 1
            else: break
        elif j == n0 - 1:
            if slA(i) < slB(j): i += 1
            else: break
        elif slA(i) <= slB(j): i += 1
        else: j += 1
        C.add((F1.xs[i] + F0.xs[j] + 1) / 2)
    C.add(bmin)
    return bmin, sorted(c for c in C if c >= bmin)

def makeG(F1, F0, q):
    bmin, C = candG(F1, F0, q)
    return prune(C, [evalG(b, F1, F0, q)[0] for b in C])

def combine(items, k, V):
    """items: list of (multiplicity, G). returns (1/k) sum mult*G on [V, inf)"""
    B = {V}
    for _, G in items:
        assert G.xs[0] <= V
        for x in G.xs:
            if x > V: B.add(x)
    B = sorted(B)
    ys = [sum(mu * G(b) for mu, G in items) / k for b in B]
    return prune(B, ys)

ZERO = PL([Fr(0)], [Fr(0)])

def lamt(l):
    t = l.bit_length() - 1
    return Fr(t) + Fr(l - 2 ** t, 2 ** t)

@lru_cache(maxsize=None)
def Rr(l):
    if l == 1: return Fr(0)
    return 1 - Fr(2, 2 ** l) + (Rr(l // 2) + Rr(l - l // 2)) / 2

def norm(g):
    return tuple(sorted(x for x in g if x > 0))

def post_pts(kL, kR):
    """distinct uncertain points: (multiplicity, q=P(inside), pos child, neg child)"""
    out = []
    for side, k in ((0, kL), (1, kR)):
        for i in range(1, k + 1):
            if 2 * i > k + 1: break
            mu = 1 if 2 * i == k + 1 else 2
            pos = (i - 1, kR) if side == 0 else (kL, i - 1)
            neg = (k - i, kR) if side == 0 else (kL, k - i)
            out.append((mu, Fr(i, k + 1), tuple(sorted(pos)), tuple(sorted(neg))))
    return out

def Npre(g):
    return 1 + sum(L * (L + 1) // 2 for L in g)

def pre_pts(g):
    out = []
    N = Npre(g)
    for L in sorted(set(g)):
        cnt = g.count(L)
        lst = list(g); lst.remove(L); rest = tuple(lst)
        for i in range(1, L + 1):
            if 2 * i > L + 1: break
            mu = cnt * (1 if 2 * i == L + 1 else 2)
            out.append((mu, Fr(i * (L - i + 1), N), tuple(sorted((i - 1, L - i))), norm(rest + (i - 1, L - i))))
    return out

@lru_cache(maxsize=None)
def Vpost(kL, kR):
    best = Fr(0)
    for _, _, pos, neg in post_pts(kL, kR):
        best = max(best, minimax(Vpost(*pos), Vpost(*neg)))
    return best

@lru_cache(maxsize=None)
def Vpre(g):
    best = Fr(0)
    for _, _, pos, neg in pre_pts(g):
        best = max(best, minimax(Vpost(*pos), Vpre(neg)))
    return best

STAT = {"maxbp": 0}

@lru_cache(maxsize=None)
def Fpost(kL, kR):
    k = kL + kR
    if k == 0: return ZERO
    items = [(mu, makeG(Fpost(*pos), Fpost(*neg), q)) for mu, q, pos, neg in post_pts(kL, kR)]
    f = combine(items, k, Vpost(kL, kR))
    STAT["maxbp"] = max(STAT["maxbp"], len(f.xs))
    return f

@lru_cache(maxsize=None)
def Fpre(g):
    k = sum(g)
    if k == 0: return ZERO
    items = [(mu, makeG(Fpost(*pos), Fpre(neg), q)) for mu, q, pos, neg in pre_pts(g)]
    f = combine(items, k, Vpre(g))
    STAT["maxbp"] = max(STAT["maxbp"], len(f.xs))
    return f

# natural learner (page 21): 0 before the first positive; afterwards majority of endpoint candidates, ties -> 0
@lru_cache(maxsize=None)
def Enat_post(kL, kR):
    k = kL + kR
    if k == 0: return Fr(0)
    tot = Fr(0)
    for mu, q, pos, neg in post_pts(kL, kR):
        pred1 = q > Fr(1, 2)
        tot += mu * (q * ((0 if pred1 else 1) + Enat_post(*pos)) + (1 - q) * ((1 if pred1 else 0) + Enat_post(*neg)))
    return tot / k

@lru_cache(maxsize=None)
def Enat_pre(g):
    k = sum(g)
    if k == 0: return Fr(0)
    tot = Fr(0)
    for mu, q, pos, neg in pre_pts(g):
        tot += mu * (q * (1 + Enat_post(*pos)) + (1 - q) * Enat_pre(neg))
    return tot / k

def crossing(f, target):
    """smallest b in the domain with f(b) <= target, or None"""
    if f.ys[0] <= target: return f.xs[0]
    for i in range(1, len(f.xs)):
        if f.ys[i] <= target:
            x0, x1, y0, y1 = f.xs[i - 1], f.xs[i], f.ys[i - 1], f.ys[i]
            return x0 + (y0 - target) * (x1 - x0) / (y0 - y1)
    return None

def report(m):
    g = (m,)
    V = Vpre(g)
    f = Fpre(g)
    check_convex(f)
    assert f.xs[0] == V
    nat = Enat_pre(g)
    lt = lamt(m + 1)
    bs = crossing(f, nat)
    print("m=%d RL_operational=%s (%.6f) R(m+1)=%s eq=%s lamt(m+1)=%s (%.6f)" % (m, V, V, Rr(m + 1), V == Rr(m + 1), lt, lt))
    print("   natural_mean=%s (%.9f)" % (nat, nat))
    print("   min_mean_at_RL=%s (%.9f)  diff_vs_natural=%s (%.3e)" % (f.ys[0], f.ys[0], f.ys[0] - nat, f.ys[0] - nat))
    print("   min_mean_at_lamt=%s (%.9f) diff=%.3e" % (f(lt), f(lt), f(lt) - nat))
    print("   bayes_optimum=%s (%.9f) reached_at_b=%s" % (f.ys[-1], f.ys[-1], f.xs[-1]))
    print("   bstar=%s (%s)  bstar>lamt:%s  root_bps=%d maxbp=%d  t=%.1fs" % (bs, None if bs is None else "%.6f" % bs, None if bs is None else bs > lt, len(f.xs), STAT["maxbp"], time.time() - T0), flush=True)
    return f
