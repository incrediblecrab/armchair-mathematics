#!/usr/bin/env python3
"""Gate for results/de-loera-mcallister-lr-quasipolynomial.

Conjecture (J. A. De Loera and T. B. McAllister, arXiv:math/0501446v1, Conjecture 4.7, page 15; cited as Conjecture 1 of
T. Magnuson and T. B. McAllister, arXiv:2610.42038v2, page 4): for dominant weights of a Lie algebra of type A, B, C or D,
every coefficient of every constituent polynomial of the quasipolynomial t -> c(t) = c^{t mu}_{t lam, t nu} (multiplicity
of V_{t mu} in V_{t lam} (x) V_{t nu}) is nonnegative.

Witnesses (e-coordinates): type C_3, lam = (3,3,3), nu = (3,3,2), mu = (5,3,1) (found by the hand check), and
type C_4, lam = (5,5,5,5), nu = (11,10,8,6), mu = (15,10,10,10) (the pipeline's original find).
Certificate: c(1) = 0, c(2) > 0, c(3) > 0. Nonzero multiplicities are closed under addition of t (lattice points of
aP + bP lie in (a+b)P), so c(t) > 0 for every t >= 2. For any quasi-period N the constituent f_1 (t = 1 mod N) has
f_1(1) = 0 and f_1(1 + N) > 0, so it is a nonzero polynomial vanishing at 1, hence has a negative coefficient.

Methods for c(t):
  1. dominant weight multiplicities of V_{t lam} by Freudenthal's formula, then the Brauer-Klimyk sum over W(C_4);
  2. weight multiplicities of V_{t lam} by counting symplectic Gelfand-Tsetlin (Zhelobenko) patterns of fixed weight,
     with no use of Weyl-group symmetry, then the Weyl character formula sum written separately.
The derived closed form (Steinberg -> Littlewood -> Pieri) is compared as a third, derived, count.
Standard library only. Exit 0 only if every check passes.
"""
import itertools
import math
import sys
import time
from fractions import Fraction
from functools import lru_cache

T0 = time.time()
OK = []


def check(name, cond):
    OK.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name + "   [%.1fs]" % (time.time() - T0), flush=True)


# ---------------------------------------------------------------- root data of C_r, e-coordinates
def positive_roots(r):
    out = []
    for i in range(r):
        for j in range(i + 1, r):
            a = [0] * r; a[i] = 1; a[j] = -1; out.append(tuple(a))
            a = [0] * r; a[i] = 1; a[j] = 1; out.append(tuple(a))
        a = [0] * r; a[i] = 2; out.append(tuple(a))
    return out


def rho_of(r):
    s = [0] * r
    for a in positive_roots(r):
        for i in range(r):
            s[i] += a[i]
    assert all(x % 2 == 0 for x in s)
    return tuple(x // 2 for x in s)


def ip(u, v):
    return sum(x * y for x, y in zip(u, v))


def add(u, v, k=1):
    return tuple(x + k * y for x, y in zip(u, v))


def dom(v):
    return tuple(sorted((abs(x) for x in v), reverse=True))


def simple_coords(v):
    """v = sum c_i alpha_i with alpha_i = e_i - e_{i+1} (i < r), alpha_r = 2 e_r; None if not in the root lattice."""
    r = len(v); s = 0; c = []
    for i in range(r - 1):
        s += v[i]; c.append(s)
    s += v[r - 1]
    if s % 2:
        return None
    c.append(s // 2)
    return c


def weyl_dim(lam, rho):
    lr = add(lam, rho); num = 1; den = 1
    for a in positive_roots(len(lam)):
        num *= ip(lr, a); den *= ip(rho, a)
    assert num % den == 0
    return num // den


# ---------------------------------------------------------------- method 1: Freudenthal + Brauer-Klimyk
def freudenthal(lam, rho):
    r = len(lam); M = lam[0]; P = positive_roots(r)

    def below(k):
        c = simple_coords(tuple(a - b for a, b in zip(lam, k)))
        return c is not None and all(x >= 0 for x in c)
    doms = [k for k in itertools.product(range(M + 1), repeat=r)
            if all(k[i] >= k[i + 1] for i in range(r - 1)) and below(k)]
    doms.sort(key=lambda k: sum(simple_coords(tuple(a - b for a, b in zip(lam, k)))))
    mult = {lam: 1}
    lr = add(lam, rho); L2 = ip(lr, lr)
    for k in doms:
        if k == lam:
            continue
        kr = add(k, rho); den = L2 - ip(kr, kr); s = 0
        for a in P:
            j = 1
            while True:
                w = add(k, a, j); m = mult.get(dom(w), 0)
                if m == 0:
                    break
                s += ip(w, a) * m; j += 1
        assert den > 0 and (2 * s) % den == 0, (k, s, den)
        mult[k] = 2 * s // den
    return mult


def weyl_group(r):
    W = []
    for p in itertools.permutations(range(r)):
        inv = sum(1 for i in range(r) for j in range(i + 1, r) if p[i] > p[j])
        for sg in itertools.product((1, -1), repeat=r):
            W.append((p, sg, (-1) ** inv * math.prod(sg)))
    return W


def act(w, v):
    p, sg, _ = w
    return tuple(sg[i] * v[p[i]] for i in range(len(v)))


def bk(mult, mu, nu, rho, W):
    """multiplicity of V_mu in V_lam (x) V_nu, from the dominant multiplicities of V_lam."""
    tot = 0; mr = add(mu, rho); nr = add(nu, rho)
    for w in W:
        k = tuple(a - b for a, b in zip(act(w, mr), nr))
        tot += w[2] * mult.get(dom(k), 0)
    return tot


def orbit_size(k, W):
    return len({act(w, k) for w in W})


# ---------------------------------------------------------------- method 2: symplectic Gelfand-Tsetlin patterns
def gt_mult(lam, kappa, sign=2):
    """Number of Zhelobenko patterns lam = l^(r) > m^(r) > l^(r-1) > ... > l^(1) > m^(1) with weight
    kappa_i = sign*|m^(i)| - |l^(i)| - |l^(i-1)| (sign = 2 is the true rule; other values are planted defects)."""
    r = len(lam)
    if any(abs(x) > lam[0] for x in kappa):
        return 0
    return _gt_count(r, tuple(lam), tuple(kappa[:r]), sign)


@lru_cache(maxsize=None)
def _gt_count(i, L, kp, sign):
    """patterns below l^(i) = L whose levels i, ..., 1 carry the weights kp[i-1], ..., kp[0]."""
    if i == 0:
        return 1
    total = 0
    sL = sum(L)
    ranges = [range(L[j + 1] if j + 1 < i else 0, L[j] + 1) for j in range(i)]
    for M in itertools.product(*ranges):
        target = sign * sum(M) - sL - kp[i - 1]  # required |l^(i-1)|
        if i == 1:
            total += 1 if target == 0 else 0
            continue
        lo = [M[j + 1] for j in range(i - 1)]; hi = [M[j] for j in range(i - 1)]
        if target < sum(lo) or target > sum(hi):
            continue
        # enumerate l^(i-1) in the box with the given sum (last entry determined)
        for head in itertools.product(*[range(lo[j], hi[j] + 1) for j in range(i - 2)]):
            last = target - sum(head)
            if lo[i - 2] <= last <= hi[i - 2]:
                total += _gt_count(i - 1, head + (last,), kp[:i - 1], sign)
    return total


def weyl_sum_from_multiplicity_function(m_of, mu, nu, rho):
    """sum over signed permutations w of sgn(w) * m(w(mu+rho) - (nu+rho)); sign computed by cycle parity."""
    r = len(mu); mr = add(mu, rho); nr = add(nu, rho); tot = 0
    for p in itertools.permutations(range(r)):
        seen = [False] * r; cycles = 0
        for i in range(r):
            if not seen[i]:
                cycles += 1; j = i
                while not seen[j]:
                    seen[j] = True; j = p[j]
        psign = 1 if (r - cycles) % 2 == 0 else -1
        for sg in itertools.product((1, -1), repeat=r):
            s = psign
            for x in sg:
                s *= x
            k = tuple(sg[i] * mr[p[i]] - nr[i] for i in range(r))
            tot += s * m_of(k)
    return tot


# ================================================================ checks
R = 4
RHO = rho_of(R)
W4 = weyl_group(R)
check("C_4 data: 16 positive roots, |W(C_4)| = 384, rho = (4,3,2,1)",
      len(positive_roots(R)) == 16 and len(W4) == 384 and RHO == (4, 3, 2, 1))

lam0, nu0, mu0 = (5, 5, 5, 5), (11, 10, 8, 6), (15, 10, 10, 10)


def fund_labels(v):
    return tuple(v[i] - v[i + 1] for i in range(len(v) - 1)) + (v[-1],)


check("the three weights are dominant integral: fundamental labels (0,0,0,5), (1,2,2,6), (5,0,0,10)",
      fund_labels(lam0) == (0, 0, 0, 5) and fund_labels(nu0) == (1, 2, 2, 6) and fund_labels(mu0) == (5, 0, 0, 10))
diff = tuple(a + b - c for a, b, c in zip(lam0, nu0, mu0))
check("lam + nu - mu = (1,5,3,1) lies in the C_4 root lattice (even coordinate sum), so t = 1 is not excluded by "
      "a lattice condition", diff == (1, 5, 3, 1) and simple_coords(diff) is not None)

# --- method 1 controls
ctrl = True
for lam in [(5, 5, 5, 5), (11, 10, 8, 6), (4, 2, 2, 1), (3, 2, 1, 0)]:
    mult = freudenthal(lam, RHO)
    ctrl &= sum(m * orbit_size(k, W4) for k, m in mult.items()) == weyl_dim(lam, RHO)
check("method 1: Freudenthal multiplicities summed over Weyl orbits equal Weyl's dimension for (5,5,5,5), "
      "(11,10,8,6), (4,2,2,1), (3,2,1,0)", ctrl)


def full_product_check(lam, nu, rho, W, mult_fn):
    bound = lam[0] + nu[0]; tot = 0; neg = False
    for mu in itertools.product(range(bound + 1), repeat=len(lam)):
        if any(mu[i] < mu[i + 1] for i in range(len(lam) - 1)):
            continue
        c = mult_fn(mu)
        neg |= c < 0
        if c:
            tot += c * weyl_dim(mu, rho)
    return (not neg) and tot == weyl_dim(lam, rho) * weyl_dim(nu, rho), tot


prod_ok = True; prod_vals = []
for lam, nu in [((1, 1, 1, 1), (2, 1, 0, 0)), ((2, 2, 2, 2), (3, 2, 1, 1))]:
    mult = freudenthal(lam, RHO)
    ok, tot = full_product_check(lam, nu, RHO, W4, lambda mu: bk(mult, mu, nu, RHO, W4))
    prod_ok &= ok; prod_vals.append(tot)
check("method 1: full decompositions satisfy sum c*dim = dim*dim (6720 and 2494800)",
      prod_ok and prod_vals == [6720, 2494800])

# --- method 2 controls
gt_dim_ok = True
for lam in [(3, 2, 1, 0), (2, 2, 1, 1), (4, 2, 2, 1)]:
    a = lam[0]
    tot = sum(gt_mult(lam, k) for k in itertools.product(range(-a, a + 1), repeat=R))
    gt_dim_ok &= tot == weyl_dim(lam, RHO)
check("method 2: Gelfand-Tsetlin counts over all weights sum to Weyl's dimension for (3,2,1,0), (2,2,1,1), (4,2,2,1)",
      gt_dim_ok)

lamI = (4, 2, 2, 1)
tableI = {k: gt_mult(lamI, k) for k in itertools.product(range(-4, 5), repeat=R)}
inv_ok = all(tableI[act(w, k)] == m for k, m in tableI.items() for w in W4)
check("method 2: Gelfand-Tsetlin counts of (4,2,2,1) are invariant under all 384 Weyl group elements on all 6561 "
      "weights of the box (the patterns single out an order and signs of the coordinates)", inv_ok)

agree = True
for lam in [(4, 2, 2, 1), (5, 5, 5, 5), (11, 10, 8, 6)]:
    for k, m in freudenthal(lam, RHO).items():
        if gt_mult(lam, k) != m:
            agree = False
check("methods 1 and 2 agree on every dominant weight multiplicity of (4,2,2,1), (5,5,5,5), (11,10,8,6)", agree)

mult22 = {}


def m22(k):
    if k not in mult22:
        mult22[k] = gt_mult((2, 2, 2, 2), k)
    return mult22[k]


ok2, tot2 = full_product_check((2, 2, 2, 2), (3, 2, 1, 1), RHO, W4,
                               lambda mu: weyl_sum_from_multiplicity_function(m22, mu, (3, 2, 1, 1), RHO))
check("method 2: full decomposition of V(2,2,2,2) (x) V(3,2,1,1) satisfies sum c*dim = dim*dim = 2494800",
      ok2 and tot2 == 2494800)

# --- printed anchor: Kapovich-Leeb-Millson example (DM06 page 15), B_2 = C_2 with omega_1(B_2) = (1,1) in C_2
R2 = 2; RHO2 = rho_of(R2); W2 = weyl_group(R2)
klm1 = []; klm2 = []
for n in range(1, 7):
    w = (n, n)
    klm1.append(bk(freudenthal(w, RHO2), w, w, RHO2, W2))
    klm2.append(weyl_sum_from_multiplicity_function(lambda k, w=w: gt_mult(w, k), w, w, RHO2))
check("anchor: the Kapovich-Leeb-Millson B_2 example of DM06 page 15 (lam = mu = nu = (1,0) in B_2 fundamental "
      "weights, = (1,1) in C_2 e-coordinates) gives 0,1,0,1,0,1 for n = 1..6 by both methods",
      klm1 == [0, 1, 0, 1, 0, 1] and klm2 == klm1)

# --- main computation
EXPECT = [0, 4, 1, 10, 4, 20, 10]
T1, T2 = 7, 5
c1 = {}; c2 = {}
for t in range(1, T1 + 1):
    lam = tuple(t * x for x in lam0); nu = tuple(t * x for x in nu0); mu = tuple(t * x for x in mu0)
    c1[t] = bk(freudenthal(lam, RHO), mu, nu, RHO, W4)
    if t <= T2:
        c2[t] = weyl_sum_from_multiplicity_function(lambda k, lam=lam: gt_mult(lam, k), mu, nu, RHO)
    print("      C_4  t = %d   method 1: %d   method 2: %s   [%.1fs]" % (t, c1[t], c2.get(t, "-"), time.time() - T0),
          flush=True)
check("C_4 witness, method 1: c(t) for t = 1..7 is 0, 4, 1, 10, 4, 20, 10", [c1[t] for t in range(1, T1 + 1)] == EXPECT)
check("C_4 witness, method 2: c(t) for t = 1..5 is 0, 4, 1, 10, 4, equal to method 1",
      [c2[t] for t in range(1, T2 + 1)] == EXPECT[:T2] and all(c2[t] == c1[t] for t in c2))
sw = [bk(freudenthal(tuple(t * x for x in nu0), RHO), tuple(t * x for x in mu0), tuple(t * x for x in lam0), RHO, W4)
      for t in (1, 2, 3)]
check("C_4 witness: method 1 with the two tensor factors swapped gives the same c(1), c(2), c(3)", sw == EXPECT[:3])


def certificate(vals):
    """True iff c(1) = 0, c(2) > 0, c(3) > 0: then c(t) > 0 for all t >= 2 and f_1 has a negative coefficient."""
    return vals[1] == 0 and vals[2] > 0 and vals[3] > 0


check("C_4 witness, certificate: c(1) = 0, c(2) > 0 and c(3) > 0 hold by both methods", certificate(c1) and certificate(c2))
check("every t in 2..1000 is a sum of 2s and 3s, so the semigroup property gives c(t) > 0 for all t >= 2",
      all(any((t - 3 * b) >= 0 and (t - 3 * b) % 2 == 0 for b in range(t // 3 + 1)) for t in range(2, 1001)))

# --- the smaller C_3 witness (found by the hand check): lam = 3 omega_3, nu = omega_2 + 2 omega_3,
#     mu = 2 omega_1 + 2 omega_2 + omega_3
R3 = 3; RHO3 = rho_of(R3); W3 = weyl_group(R3)
l3, n3, m3 = (3, 3, 3), (3, 3, 2), (5, 3, 1)
check("C_3 data: 9 positive roots, |W(C_3)| = 48, rho = (3,2,1); the weights have fundamental labels (0,0,3), "
      "(0,1,2), (2,2,1); lam + nu - mu = (1,3,4) lies in the root lattice",
      len(positive_roots(R3)) == 9 and len(W3) == 48 and RHO3 == (3, 2, 1)
      and fund_labels(l3) == (0, 0, 3) and fund_labels(n3) == (0, 1, 2) and fund_labels(m3) == (2, 2, 1)
      and simple_coords(tuple(a + b - c for a, b, c in zip(l3, n3, m3))) is not None)
c3ok = True
for lam in [(3, 3, 3), (3, 3, 2), (4, 2, 1)]:
    a = lam[0]
    mult = freudenthal(lam, RHO3)
    c3ok &= sum(m * orbit_size(k, W3) for k, m in mult.items()) == weyl_dim(lam, RHO3)
    c3ok &= sum(gt_mult(lam, k) for k in itertools.product(range(-a, a + 1), repeat=R3)) == weyl_dim(lam, RHO3)
    c3ok &= all(gt_mult(lam, k) == m for k, m in mult.items())
check("C_3 controls: for (3,3,3), (3,3,2), (4,2,1) both methods give Weyl's dimension and agree on every dominant "
      "weight", c3ok)
d1 = {}; d2 = {}
TC1, TC2 = 11, 7
for t in range(1, TC1 + 1):
    lam = tuple(t * x for x in l3); nu = tuple(t * x for x in n3); mu = tuple(t * x for x in m3)
    d1[t] = bk(freudenthal(lam, RHO3), mu, nu, RHO3, W3)
    if t <= TC2:
        d2[t] = weyl_sum_from_multiplicity_function(lambda k, lam=lam: gt_mult(lam, k), mu, nu, RHO3)
    print("      C_3  t = %d   method 1: %d   method 2: %s   [%.1fs]" % (t, d1[t], d2.get(t, "-"), time.time() - T0),
          flush=True)
EXP3 = [0, 3, 1, 6, 3, 10, 6, 15, 10, 21, 15]
check("C_3 witness, method 1: c(t) for t = 1..11 is 0, 3, 1, 6, 3, 10, 6, 15, 10, 21, 15",
      [d1[t] for t in range(1, TC1 + 1)] == EXP3)
check("C_3 witness, method 2: c(t) for t = 1..7 equals method 1", all(d2[t] == d1[t] for t in d2) and len(d2) == TC2)
check("C_3 witness: the certificate c(1) = 0, c(2) = 3 > 0, c(3) = 1 > 0 holds by both methods",
      certificate(d1) and certificate(d2) and d1[2] == 3 and d1[3] == 1)
sw3 = [bk(freudenthal(tuple(t * x for x in n3), RHO3), tuple(t * x for x in m3), tuple(t * x for x in l3), RHO3, W3)
       for t in (1, 2, 3)]
check("C_3 witness: swapping the tensor factors gives the same c(1), c(2), c(3)", sw3 == EXP3[:3])
check("C_3 witness (fit, not a proof): the computed odd values equal (t^2 - 1)/8 and the even values (t+2)(t+4)/8 "
      "for t <= 11", all(8 * d1[t] == (t * t - 1 if t % 2 else (t + 2) * (t + 4)) for t in d1))


# --- derived closed form (the run's Steinberg -> Littlewood -> Pieri reduction): a third, derived, count
def pieri(t):
    g = (6 * t, 5 * t, 3 * t, t, 0); cnt = 0
    for b1 in range(g[1], g[0] + 1):
        for b2 in range(g[2], g[1] + 1):
            for b3 in range(g[3], g[2] + 1):
                b4 = 10 * t - b1 - b2 - b3
                if g[4] <= b4 <= g[3] and b1 % 2 == 0 and b2 % 2 == 0 and b3 % 2 == 0 and b4 % 2 == 0:
                    cnt += 1
    return cnt


def closed(t):
    return math.comb(t // 2 + 3, 3) if t % 2 == 0 else math.comb((t + 3) // 2, 3)


check("C_4 derived Pieri count equals the computed c(t) for t = 1..7", all(pieri(t) == c1[t] for t in range(1, T1 + 1)))
check("derived Pieri count equals C(t/2+3,3) (t even) and C((t+3)/2,3) (t odd) for t = 1..25",
      all(pieri(t) == closed(t) for t in range(1, 26)))


def interp(points):
    """coefficients (constant first) of the polynomial through the given points, exact."""
    n = len(points); coeffs = [Fraction(0)] * n
    for i, (xi, yi) in enumerate(points):
        basis = [Fraction(1)]; den = Fraction(1)
        for j, (xj, _) in enumerate(points):
            if j == i:
                continue
            basis = [Fraction(0)] + basis
            for d in range(len(basis) - 1):
                basis[d] -= xj * basis[d + 1]
            den *= (xi - xj)
        for d in range(n):
            coeffs[d] += yi * basis[d] / den
    return coeffs


odd_c = interp([(t, c1[t]) for t in (1, 3, 5, 7)])
check("on the derived closed form the odd constituent is (t^3 + 3t^2 - t - 3)/48: linear coefficient -1/48",
      odd_c == [Fraction(-3, 48), Fraction(-1, 48), Fraction(3, 48), Fraction(1, 48)]
      and all(sum(cf * t ** d for d, cf in enumerate(odd_c)) == closed(t) for t in range(1, 26, 2)))

# --- planted defects
bad_rho = (4, 3, 2, 0)
mult = freudenthal((1, 1, 1, 1), RHO)
okb, _ = full_product_check((1, 1, 1, 1), (2, 1, 0, 0), RHO, W4, lambda mu: bk(mult, mu, (2, 1, 0, 0), bad_rho, W4))
check("planted: a wrong rho (4,3,2,0) inside the Brauer-Klimyk sum breaks the product control", not okb)
bad_tot = sum(gt_mult((3, 2, 1, 0), k, sign=1) for k in itertools.product(range(-3, 4), repeat=R))
check("planted: a wrong Gelfand-Tsetlin weight rule (|m| instead of 2|m|) breaks the dimension control",
      bad_tot != weyl_dim((3, 2, 1, 0), RHO))
check("planted: the certificate does not fire on the Kapovich-Leeb-Millson sequence (zero on all odd n)",
      not certificate({1: klm1[0], 2: klm1[1], 3: klm1[2]}))
lam = (5, 5, 5, 5); nu = (11, 10, 8, 6); mu_bad = (15, 10, 10, 9)
check("planted: a target with odd |lam| + |nu| - |mu| gives multiplicity 0 by both methods",
      bk(freudenthal(lam, RHO), mu_bad, nu, RHO, W4) == 0
      and weyl_sum_from_multiplicity_function(lambda k: gt_mult(lam, k), mu_bad, nu, RHO) == 0)

print()
print("%d of %d checks passed" % (sum(OK), len(OK)))
if all(OK):
    print("ALL CHECKS PASSED")
sys.exit(0 if all(OK) else 1)
