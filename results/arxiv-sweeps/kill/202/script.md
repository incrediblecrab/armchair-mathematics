```python
import sys
import time

START = time.monotonic()
sys.dont_write_bytecode = True

import json
from fractions import Fraction as Q
from functools import lru_cache
from heapq import nsmallest
from itertools import combinations, product
from math import isqrt, prod

# Strict reading: the nondegenerate basis is specified before the h's.
# A certificate below refutes that universal fixed-basis assertion only.
# Failure for even many specified bases does not refute the variable-basis
# assertion. The supplied evidence gives no numerical exhaustive cutoff.
#
# Search a subfamily, not a purported complete field database: maximal
# monogenic quartic presentations, b=O, and f the product of two distinct
# simple degree-one primes over p. O/f is additively noncyclic. No
# coprimality or overflow-class hypothesis from Theorem 21 is imposed.
# Polynomial coefficients and field-element coordinates are low degree first.

LIMIT = START + 835
VERIFY_LIMIT = START + 880
PRIMES = (2, 3, 5, 7, 11, 13)  # includes norms beyond the suggested 100
A_PRIMES = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
ONE = (1, 0, 0, 0)
E = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))
S = 1 << 36


class Expired(Exception):
    pass


def tick():
    if time.monotonic() >= LIMIT:
        raise Expired


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def ev(c, x):
    s = 0
    for v in reversed(c):
        s = s * x + v
    return s


def xt(F, z):
    a, b, c, d = F
    i, j, k, l = z
    return -a*l, i-b*l, j-c*l, k-d*l


def rows(F, z):
    t = xt(F, z)
    u = xt(F, t)
    return z, t, u, xt(F, u)


def mul(F, x, y):
    return tuple(sum(a*b for a, b in zip(x, col)) for col in zip(*rows(F, y)))


def det3(m):
    (a, b, c), (d, e, f), (g, h, i) = m
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)


def cof(m, i, j):
    minor = [r[:j] + r[j+1:] for k, r in enumerate(m) if k != i]
    return (-1 if (i+j) % 2 else 1) * det3(minor)


def det(m):
    return sum(x*cof(m, 0, j) for j, x in enumerate(m[0]) if x)


def norm(F, z):
    return det(rows(F, z))


def inv_unit(F, z):
    m = rows(F, z)
    n = det(m)
    require(abs(n) == 1, "attempt to invert a nonunit")
    return tuple(n*cof(m, j, 0) for j in range(4))


def power(F, z, k):
    if k < 0:
        z, k = inv_unit(F, z), -k
    v = ONE
    while k:
        tick()
        if k & 1:
            v = mul(F, v, z)
        k //= 2
        if k:
            z = mul(F, z, z)
    return v


def word(F, v, w, i, j):
    return mul(F, power(F, v, i), power(F, w, j))


def derivative(F):
    return F[1], 2*F[2], 3*F[3], 4


def field_disc(F):
    # Gauss's lemma: a reducible monic quartic has an integer linear
    # factor or factors (X^2+sX+d)(X^2+tX+e) over Z.
    a, b, c, h = F
    if not a:
        return None
    for d in range(-abs(a), abs(a)+1):
        tick()
        if not d or a % d:
            continue
        if not ev(F+(1,), d):
            return None
        e = a // d
        delta = h*h - 4*(c-d-e)
        if delta < 0:
            continue
        k = isqrt(delta)
        if k*k == delta and not (h+k) % 2:
            for s in ((h+k)//2, (h-k)//2):
                if s*e + (h-s)*d == b:
                    return None
    D = norm(F, derivative(F))
    if not -20000 <= D < 0:
        return None
    for k in range(2, isqrt(-D)+1):
        tick()
        if D % (k*k) == 0:
            return None
    # Negative discriminant gives exactly two real roots in degree four;
    # squarefree discriminant proves Z[theta] is the full integer ring.
    return D


def interval_product(x, y):
    a, b = x
    c, d = y
    t = (a*c, a*d, b*c, b*d)
    return min(t), max(t)


def abs_interval(x):
    a, b = x
    return (0 if a <= 0 <= b else min(abs(a), abs(b)), max(abs(a), abs(b)))


def real_tables(F):
    # All endpoints are integers in units of 1/S.
    a, b, c, d = F

    def sign_value(t):
        return (((t+d*S)*t+c*S**2)*t+b*S**3)*t+a*S**4

    M = (2 + max(map(abs, F))) * S
    for middle in range(-M, M+1, S//16):
        tick()
        if sign_value(middle) < 0:
            break
    else:
        return None
    tables = []
    for lo, hi in ((-M, middle), (middle, M)):
        neg = sign_value(lo) < 0
        while hi-lo > 1:
            tick()
            t = (lo+hi)//2
            if (sign_value(t) < 0) == neg:
                lo = t
            else:
                hi = t
        tab = [(S, S)]
        for _ in range(3):
            l, h = interval_product(tab[-1], (lo, hi))
            tab.append((l//S, -((-h)//S)))
        tables.append(tab)
    return tables


def box(tab, z):
    lo = hi = 0
    for (a, b), k in zip(tab, z):
        if k < 0:
            a, b = b, a
        lo += k*a
        hi += k*b
    return lo, hi


def sqrt_upper(q):
    # Strict rational upper bound, including at a perfect square.
    return Q(isqrt((q.numerator << 20)//q.denominator)+1, 1024)


def dual_polys(F):
    # Coefficients in Y of F_monic(Y)/(Y-theta).
    f = F+(1,)
    return tuple(f[j+1:]+(0,)*j for j in range(4))


def geometry(F, D):
    tabs = real_tables(F)
    if tabs is None:
        return None
    dual = []
    for z in dual_polys(F):
        v = []
        for tab in tabs:
            a, b = abs_interval(box(tab, z))
            c, d = abs_interval(box(tab, derivative(F)))
            if not a or not c:
                return None
            v.append((Q(a, d), Q(b, c)))
        # d_j=z(theta)/F'(theta) is trace-dual to theta^j.
        # Its complex absolute value squared follows from its exact norm.
        cabs = sqrt_upper(abs(Q(norm(F, z), D))/(v[0][0]*v[1][0]))
        dual.append((v[0][1], v[1][1], cabs))
    return tabs, dual


def floor_log2(q):
    k = q.numerator.bit_length() - q.denominator.bit_length()
    if k >= 0:
        return k - int(q.numerator < q.denominator << k)
    return k - int(q.numerator << -k < q.denominator)


def log_bounds(b):
    # Enclose 64 log_2(x) by integers using comparisons of integers only.
    a, c = b
    return floor_log2(Q(a, S)**64), floor_log2(Q(c, S)**64)+1


def log_vector(tabs, z):
    return tuple(log_bounds(box(t, z)) for t in tabs)


def area(v, w):
    a, b = interval_product(v[0], w[1])
    c, d = interval_product(v[1], w[0])
    return a-d, b-c


def unit_certificate(F, geom, v, w):
    # Prove generation, not merely independence or small regulator.
    # Subtract nearest integer coordinates in the two real log vectors:
    # every coset then contains a unit with log coordinates s,t in
    # [-1/2,1/2]. Exhaustively exclude nonidentity units in that cell.
    tabs, dual = geom
    if any(norm(F, z) != 1 or any(box(T, z)[0] <= 0 for T in tabs)
           for z in (v, w)):
        return None
    V, W = log_vector(tabs, v), log_vector(tabs, w)
    amin, amax = abs_interval(area(V, W))
    if not amin:
        return None
    B = []
    for T in tabs:
        m = Q(1)
        for z in (v, w):
            l, h = box(T, z)
            m *= max(Q(h, S), Q(S, l))
        B.append(sqrt_upper(m))
    # 1/B[i] <= real value <= B[i]; norm one bounds the complex pair.
    C = sqrt_upper(B[0]*B[1])
    bounds = tuple(int(B[0]*a + B[1]*b + 2*C*c) for a, b, c in dual)
    if prod(2*k+1 for k in bounds) > 180000:
        return None  # inconclusive; never accept an incomplete certificate
    for z in product(*(range(-k, k+1) for k in bounds)):
        tick()
        if z == ONE:
            continue
        boxes = [box(T, z) for T in tabs]
        if any(h*m.numerator < S*m.denominator or l*m.denominator > S*m.numerator
               for (l, h), m in zip(boxes, B)):
            continue
        if norm(F, z) != 1:
            continue
        if min(l for l, h in boxes) <= 0:
            return None
        Z = tuple(log_bounds(b) for b in boxes)
        # Cramer's rule: certainly outside the centered cell?
        if 2*abs_interval(area(Z, W))[0] > amax:
            continue
        if 2*abs_interval(area(V, Z))[0] > amax:
            continue
        return None
    return bounds


@lru_cache(maxsize=48)
def positive_basis(F):
    D = field_disc(F)
    if D is None:
        return None
    geom = geometry(F, D)
    if geom is None:
        return None
    tabs, _ = geom
    seeds = {}
    tried = set()
    mixed = None

    def add(z):
        if z == ONE or any(box(t, z)[0] <= 0 for t in tabs):
            return
        if box(tabs[0], z)[1] < S:
            z = inv_unit(F, z)
        if z in seeds or any(box(t, z)[0] <= 0 for t in tabs):
            return
        logs = log_vector(tabs, z)
        cost = sum(abs_interval(b)[1] for b in logs)
        seeds[z] = (cost, logs)
        if len(seeds) > 18:
            del seeds[max(seeds, key=lambda x: (seeds[x][0], x))]

    for height in range(1, 5):
        for z in product(range(-height, height+1), repeat=4):
            tick()
            if max(map(abs, z)) != height or abs(norm(F, z)) != 1:
                continue
            b0, b1 = (box(t, z) for t in tabs)
            if b0[0] <= 0 <= b0[1] or b1[0] <= 0 <= b1[1]:
                continue
            if b0[1] < 0:
                z = tuple(-x for x in z)
                b1 = -b1[1], -b1[0]
            if b1[0] > 0:
                add(z)
            else:
                if mixed is None:
                    mixed = z, inv_unit(F, z)
                add(mul(F, mixed[0], z))
                add(mul(F, mixed[1], z))

        def pairs():
            for v, w in combinations(sorted(seeds), 2):
                tick()
                if (v, w) not in tried:
                    lo, hi = abs_interval(area(seeds[v][1], seeds[w][1]))
                    if lo:
                        yield hi, seeds[v][0]+seeds[w][0], v, w

        for _, _, v, w in nsmallest(6, pairs()):
            tick()
            tried.add((v, w))
            if unit_certificate(F, geom, v, w) is not None:
                return D, v, w
    return None


def simple_roots(F, p):
    out = []
    for t in range(p):
        tick()
        if ev(F+(1,), t) % p == 0 and ev(derivative(F), t) % p:
            out.append(t)
    return out


def auxiliary(F, D, p):
    for ell in A_PRIMES:
        tick()
        if ell != p and D % ell:
            rr = simple_roots(F, ell)
            if rr:
                return ell, rr[0]
    return None


def character(z, p, a, b):
    return ev(z, a)*pow(ev(z, b) % p, -1, p) % p


def kernel(F, v, w, p, a, b):
    # O/f = F_p x F_p; integer residues are precisely the diagonal.
    A, B = (character(z, p, a, b) for z in (v, w))
    e = 1
    while pow(A, e, p) != 1:
        tick()
        e += 1
    for j in range(1, p):
        for i in range(e):
            tick()
            if pow(A, i, p)*pow(B, j, p) % p == 1:
                return e, i, j
    raise ArithmeticError("finite residue kernel not found")


def matrices(height):
    for a, b, c, d in product(range(-height, height+1), repeat=4):
        tick()
        if max(abs(a), abs(b), abs(c), abs(d)) == height and abs(a*d-b*c) == 1:
            yield a, b, c, d


def trace_numerator(F, u, w):
    # det(1,u,w,y) = Tr((z/F'(theta))*y), with common F' cancelling
    # in the ratio. Zero is exactly the forbidden Q-linear degeneracy.
    a, b, c = u[1:]
    d, e, f = w[1:]
    lam = (0, b*f-c*e, c*d-a*f, a*e-b*d)
    return tuple(sum(k*x for k, x in zip(lam, col))
                 for col in zip(*dual_polys(F)))


def valuation(F, z, p, root):
    # Simple root gives K_P=Q_p. Nonzero z cannot vanish at all lifts.
    m, k = p, 0
    inv = pow(ev(derivative(F), root) % p, -1, p)
    while True:
        tick()
        if ev(z, root) % m:
            return k
        digit = (-(ev(F+(1,), root)//m)*inv) % p
        root += m*digit
        m *= p
        k += 1


def verify(F, p, a, b, aux, v, w, ker, M, eps):
    # Independent obstruction calculation from the defining integrality
    # lattice; neither the trace numerator nor its valuations are used.
    D = field_disc(F)
    require(D is not None, "uncertified integer ring or signature")
    geom = geometry(F, D)
    require(geom is not None, "could not isolate field geometry")
    bounds = unit_certificate(F, geom, v, w)
    require(bounds is not None, "positive unit basis not certified")
    ell, t = aux
    for prime in (p, ell):
        require(prime >= 2, "invalid prime")
        for d in range(2, isqrt(prime)+1):
            tick()
            require(prime % d != 0, "composite ideal parameter")
    require(0 <= a < b < p and all(ev(F+(1,), x) % p == 0 and
            ev(derivative(F), x) % p for x in (a, b)), "bad modulus primes")
    require(ell != p and ev(F+(1,), t) % ell == 0 and D % ell != 0,
            "auxiliary quotient not certified")
    # (ell,theta-t) has cyclic quotient F_ell and is prime to f and O.
    # Check the final exponent matrix by index, independently of the HNF
    # construction: its columns must span the entire residue kernel.
    e, i, j = ker
    k, l, m, n = M
    exps = ((e*k+i*l, j*l), (e*m+i*n, j*n))
    A, B = character(v, p, a, b), character(w, p, a, b)
    for order in range(1, p):
        tick()
        if pow(A, order, p) == pow(B, order, p) == 1:
            break
    else:
        raise ArithmeticError("invalid residue characters")
    # The joint exponent is the image order since F_p^* is cyclic.
    (s1, t1), (s2, t2) = exps
    require(abs(s1*t2-s2*t1) == order, "incorrect residue-kernel index")
    for (s, h), z in zip(exps, eps):
        require(word(F, v, w, s, h) == z and ev(z, a) % p == ev(z, b) % p
                and norm(F, z) == 1 and all(box(T, z)[0] > 0 for T in geom[0]),
                "incorrect specified unit basis")

    g = (a*b, -a-b, 1, 0)
    L = ((p, 0, 0, 0), (0, p, 0, 0), g, xt(F, g))
    require(abs(det(L)) == p*p and all(ev(y, a) % p == ev(y, b) % p == 0
                                       for y in L), "incorrect ideal lattice")
    # Hence L is the simultaneous evaluation kernel (index p^2), q=p.
    # F0(x)=det(1,u,w,x) in the power basis. For any admissible h the
    # normalized determinant A_h(x) is c_h F0(x/h), c_h in Q^*:
    # multiplying all four arguments by h multiplies the determinant by
    # Norm(h), and changing the oriented lattice basis is a rational scale.
    # Directly from the definition, D_h^{-1}=(h/c_h) C with
    # C={x:F0(xL) integral}. Its coordinate lattice is T^{-1} Z^4.
    uv = mul(F, *eps)
    data = []
    for u in eps:
        tick()

        def functional(x):
            return det((ONE, u, uv, x))

        require(any(functional(y) for y in E), "degenerate permutation")
        T = tuple(tuple(functional(mul(F, y, x)) for x in E) for y in L)
        den = det(T)
        require(den != 0, "singular defining pairing")
        cols = [tuple(cof(T, col, row) for row in range(4)) for col in range(4)]
        require(all(sum(T[r][k]*cols[c][k] for k in range(4)) ==
                    (den if r == c else 0) for r in range(4) for c in range(4)),
                "incorrect adjugate lattice")

        def lattice_value(root):
            # Minimum valuation of all four integer numerator generators.
            # Independently lift by enumerating all digits and checking
            # the defining polynomial, not by using the search lift.
            mod, depth = p, 0
            while True:
                tick()
                if any(ev(z, root) % mod for z in cols):
                    return depth
                hits = []
                for digit in range(p):
                    tick()
                    r = root + digit*mod
                    if ev(F+(1,), r) % (mod*p) == 0:
                        hits.append(r)
                require(len(hits) == 1, "nonunique local embedding")
                root, mod, depth = hits[0], mod*p, depth+1

        data.append((lattice_value(a), lattice_value(b), den))
    # Both local valuations of the rational denominator det(T) agree.
    # h/q in 1+L implies v_P(h)=v_Q(h)=1, and rational c_h also has
    # equal valuations here. Thus the P-minus-Q gap is an invariant of
    # the actual D_h^{-1}, for EVERY h satisfying the congruence.
    # In particular it holds for every h additionally satisfying the
    # exact additive-generator condition; no bound on h is involved.
    require(data[0][0]-data[0][1] != data[1][0]-data[1][1],
            "defining lattices did not confirm the obstruction")
    return {
        "monic_polynomial_low_to_high": F+(1,),
        "integer_basis": ["1", "theta", "theta^2", "theta^3"],
        "discriminant": D,
        "b": "O",
        "f_generators": [(p, 0, 0, 0), g],
        "q": p,
        "a_generators": [(ell, 0, 0, 0), (-t, 1, 0, 0)],
        "N": ell,
        "positive_unit_basis": (v, w),
        "centered_cell_coefficient_bounds": bounds,
        "epsilon_exponents_in_positive_basis": exps,
        "epsilon_power_basis_coordinates": eps,
        "local_primes_p_and_theta_roots": (p, a, b),
        "permutation_order": ["12", "21"],
        "adjugate_min_valuations_P_Q_and_denominator": data,
    }


count = 0
last = None
verifying = False


def search():
    global count, last, LIMIT, verifying
    # Increasing cost shells: polynomial height + prime-list index +
    # basis-change height. Within each shell stream, do not catalogue.
    for cost in range(2, 4+len(PRIMES)-1+3+1):
        for h in range(1, 5):
            for pi, p in enumerate(PRIMES):
                tick()
                mh = cost-h-pi
                if not 1 <= mh <= 3:
                    continue
                for F in product(range(-h, h+1), repeat=4):
                    tick()
                    if not F[0] or max(map(abs, F)) != h:
                        continue
                    if F[3] < 0 or (F[3] == 0 and F[1] < 0):
                        continue  # reflection theta -> -theta
                    roots = simple_roots(F, p)
                    if len(roots) < 2:
                        continue
                    base = positive_basis(F)
                    if base is None:
                        continue
                    D, v, w = base
                    aux = auxiliary(F, D, p)
                    if aux is None:
                        continue
                    for a, b in combinations(roots, 2):
                        tick()
                        ker = kernel(F, v, w, p, a, b)
                        e, i, j = ker
                        V, W = power(F, v, e), word(F, v, w, i, j)
                        for M in matrices(mh):
                            tick()
                            k, l, m, n = M
                            u = word(F, V, W, k, l)
                            t = word(F, V, W, m, n)
                            uv = mul(F, u, t)
                            z = trace_numerator(F, u, uv)
                            y = trace_numerator(F, t, uv)
                            if not any(z) or not any(y):
                                continue
                            va = valuation(F, z, p, a)-valuation(F, y, p, a)
                            vb = valuation(F, z, p, b)-valuation(F, y, p, b)
                            count += 1
                            last = (cost, F, p, a, b, M)
                            if va != vb:
                                verifying = True
                                LIMIT = VERIFY_LIMIT
                                return verify(F, p, a, b, aux, v, w, ker, M, (u, t))
    return None


def main():
    status, witness = "none_found", None
    try:
        witness = search()
        if witness is None:
            note = "The two-prime obstruction was absent on the completed subsearch, which does not establish existence."
        else:
            status = "counterexample"
            note = "The defining lattices rule out every admissible family for the specified basis, not for all choices of basis."
    except Expired:
        if verifying:
            status = "error"
            note = "Independent verification did not finish within the time budget."
        else:
            note = "The time budget ended the exact obstruction search without a verified counterexample."
    except Exception as exc:
        status = "error"
        note = "The computation stopped on %s: %s." % (type(exc).__name__, str(exc))
    checked = (
        "First %d nondegenerate cases of the deterministic search() stream, "
        "through (cost,F_without_leading_one,p,root_P,root_Q,GL_rows)=%s; "
        "tested the two-prime obstruction, not existence by bounded h enumeration. "
        "Candidates: quartic coefficient height 1..4 modulo reflection, squarefree "
        "discriminant -20000..-1, positive basis certified by positive_basis(), "
        "b=O, f=P*Q for simple roots at p=2,3,5,7,11,13, first eligible auxiliary "
        "prime/root in auxiliary(), GL entry height 1..3; failed field or unit "
        "certifications and degenerate bases are not counted."
        % (count, json.dumps(last, separators=(",", ":")))
    )
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note),
                     separators=(",", ":")))


if __name__ == "__main__":
    main()
```
