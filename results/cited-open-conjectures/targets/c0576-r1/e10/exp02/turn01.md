```python
from itertools import combinations, product
from fractions import Fraction
from math import isqrt, lcm
import numpy as np
from scipy.optimize import linprog

E = tuple(range(10))
Q = (0, 7, 8, 9)
special = [tuple(map(int, h)) for h in
           ("0123", "0456", "0157", "0247", "0168", "0348", "0269", "0359")]
L = list(combinations(E, 2))
li = {l: j for j, l in enumerate(L)}
T = list(combinations(Q, 3))
common = special + [t for t in combinations(E, 3)
                    if not any(set(t) <= set(h) for h in special + [Q])]
H = common + T
HC = common + [Q]
assert len(H) == 96 and len(HC) == 93
assert all(len(set(g) & set(h)) <= 2 for g, h in combinations(special + [Q], 2))

def inc(hs):
    return np.array([[i in h and j in h for i, j in L] for h in hs], dtype=np.int64)

I, IC = inc(H), inc(HC)
qedges = list(combinations(Q, 2))
params = np.array(list(product(*([(0, 2, 4)] * 6 + [(0, 2), (1, 2)]))), dtype=np.int64)
off = np.array(list(product(range(3), repeat=4)), dtype=np.int64)
n, no = len(params), len(off)
B = np.zeros((n, len(L)), dtype=np.int64)
B[:, [li[l] for l in qedges + [(1, 2)]]] = params[:, :7]

def star(h, p):
    return B[:, [li[tuple(sorted((p, q)))] for q in h if q != p]].sum(axis=1)

def minimum(h):
    # Point intervals give stars. For the empty interval the fractional
    # matching vertices on <=4 points are matchings or half-triangles.
    # A half-triangle is dominated by its largest star.
    tests = [star(h, p) for p in h]
    if len(h) == 4:
        for j in h[1:]:
            tests.append(B[:, li[(h[0], j)]] + B[:, li[tuple(q for q in h if q not in (h[0], j))]])
    return np.maximum.reduce(tests)

cm = np.column_stack([minimum(h) for h in common])
cm[:, :len(special)] += params[:, -1, None]
tm = np.column_stack([minimum(t) for t in T])
cq = minimum(Q)
C = np.column_stack((cm, tm))
CC = np.column_stack((cm, cq))
O = np.column_stack((np.zeros((no, len(common)), dtype=np.int64), off))
ct = tm[:, None, :] + off[None, :, :]

def C2(x):
    return x * (x - 1) // 2

def C3(x):
    return x * (x - 1) * (x - 2) // 6

def constants(c, incidence):
    k1 = incidence.sum(axis=0) - 1
    w = k1 * B - c @ incidence  # delta_L = a + w_L
    v = -(c**3).sum(1) + (k1 * B**3 - 3 * w * B**2).sum(1)
    p = -C3(c).sum(1) + ((1 - w) * C2(B) + k1 * C3(B)).sum(1)
    return v, p, w

vr, pr, w = constants(C, I)
vc, pc, _ = constants(CC, IC)
oi = O @ I
v0 = vr[:, None] - (ct**3 - tm[:, None, :]**3).sum(2) + 3 * (B**2) @ oi.T
p0 = pr[:, None] - (C3(ct) - C3(tm[:, None, :])).sum(2) + C2(B) @ oi.T
s2, sbin = (B**2).sum(1), C2(B).sum(1)
defect = p0 - pc[:, None]
local = C3(cq)[:, None] - C3(ct).sum(2)
for l in qedges:
    j = li[l]
    b = B[:, j, None]
    surrounding = ct[:, :, I[-4:, j].astype(bool)].sum(2)
    local += C3(b) - (b + cq[:, None] - surrounding) * C2(b)
assert np.array_equal(defect, local)

# Necessary a from all [line,E] intervals and the point-square cuts.
need = np.zeros((n, no), dtype=np.int64)
for j in range(len(L)):
    np.maximum(need, oi[None, :, j] - w[:, None, j], out=need)
upper = []
for p in E:
    js = [j for j, h in enumerate(H) if p in h]
    others = [q for q in E if q != p]
    mat = np.array([[q in H[j] for q in others] for j in js], dtype=np.int64)
    base = star(E, p)
    r0 = C[:, js] - np.column_stack([star(H[j], p) for j in js])
    ro = O[:, js]
    assert r0.min() >= 0
    sq = (r0**2).sum(1)[:, None] + 2 * r0 @ ro.T + (ro**2).sum(1)[None, :]
    squares = np.arange(isqrt(int(sq.max())) + 2, dtype=np.int64)**2
    np.maximum(need, base[:, None] + np.searchsorted(squares, sq), out=need)
    upper.append((p, mat, base, r0, ro))
mat = np.array([[q in f for q in E] for f in L + H], dtype=np.int64)
upper.append(("empty", mat, np.zeros(n, dtype=np.int64), np.column_stack((B, C)),
              np.column_stack((np.zeros((no, len(L)), dtype=np.int64), O))))

# For each profile keep the largest admissible a for each score test.
# Upper-interval feasibility is monotone in a, by padding the weights.
capneg, capzero, capbig = [np.full((n, no), -1, dtype=np.int64) for _ in range(3)]
raw = quick = raw_control_zero = 0
for a in range(1, 19):
    V = a**3 + v0 - 3 * a * s2[:, None]
    P = C3(a - 1) + p0 - a * sbin[:, None]
    neg = (V > 0) & (P < 0)
    raw += int(neg.sum())
    quick += int((neg & (need <= a)).sum())
    raw_control_zero += int((neg & ((C3(a-1) + pc - a*sbin)[:, None] == 0)).sum())
    capneg[neg] = a
    capzero[(V > 0) & (P == 0)] = a
    capbig[V > 0] = a

print("Q edge order:", qedges, "triple order:", T)
print("profiles:", n*no, "divisors:", 18*n*no, "local identity checked on all profiles")
print("V>0,P<0:", raw, "of which comparator P=0:", raw_control_zero,
      "after line and point-square cuts:", quick,
      "surviving distinct profiles:", int((capneg >= need).sum()), flush=True)

# Floating LP is only a witness finder. Both acceptance and rejection
# use integer inequalities. Each rejected interval supplies a valid cut
# for all profiles, not just for the one passed to the LP.
def rational_vector(z):
    f = [Fraction(float(t)).limit_denominator(10000) for t in z]
    d = lcm(*(x.denominator for x in f))
    assert d < 10**7
    return np.array([int(x*d) for x in f], dtype=np.int64), d

stats = {"oracle": 0, "LP": 0, "dual_cuts": 0}
def nef(i, j, a):
    assert a >= need[i, j]
    stats["oracle"] += 1
    for name, mat, base, r0, ro in upper:
        rhs = r0[i] + ro[j]
        budget = int(a - base[i])
        assert budget >= 0
        if rhs.sum() <= budget:
            continue  # Put each row's demand on any one of its elements.
        sel = rhs > 0
        M, h = mat[sel], rhs[sel]
        stats["LP"] += 1
        sol = linprog(np.ones(M.shape[1]), A_ub=-M, b_ub=-h,
                      bounds=(0, None), method="highs")
        assert sol.success, (name, sol.message)
        x, den = rational_vector(sol.x)
        assert np.all(x >= 0) and np.all(M @ x >= den*h)
        if x.sum() <= den*budget:
            continue
        y, den = rational_vector(-sol.ineqlin.marginals)
        assert np.all(y >= 0) and np.all(M.T @ y <= den) and h @ y > den*budget
        val = (r0[:, sel] @ y)[:, None] + (ro[:, sel] @ y)[None, :]
        np.maximum(need, base[:, None] + (val + den-1)//den, out=need)
        assert need[i, j] > a
        stats["dual_cuts"] += 1
        return False
    return True

order = np.argsort(defect.ravel(), kind="stable")
def first(label, cap):
    ids = order[(cap >= need).ravel()[order]]
    for idx in ids:
        i, j = divmod(int(idx), no)
        a = int(cap[i, j])
        if a < need[i, j] or not nef(i, j, a):
            continue
        print(label, dict(a=a, q_b=params[i, :6].tolist(), b12=int(params[i, 6]),
                          s=int(params[i, 7]), offsets=off[j].tolist(),
                          cT=ct[i,j].tolist(), cQ=int(cq[i]),
                          V=int(a**3 + v0[i,j] - 3*a*s2[i]),
                          P=int(C3(a-1) + p0[i,j] - a*sbin[i]),
                          comparator_V=int(a**3 + vc[i] - 3*a*s2[i]),
                          comparator_P=int(C3(a-1) + pc[i] - a*sbin[i]),
                          defect=int(defect[i,j])), flush=True)
        return
    print(label, "NONE", flush=True)

first("big-nef negative", capneg)
first("most negative defect, relaxed nef", np.full_like(capbig, 18))
first("most negative defect, relaxed big-nef", capbig)
first("most negative defect ending at relaxed big-nef P=0", capzero)
print("exact oracle statistics:", stats)
```
