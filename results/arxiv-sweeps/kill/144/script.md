```python
import time

START = time.monotonic()
DEADLINE = START + 820.0  # Reserve a separate verification window.

import json
from collections import deque
from fractions import Fraction
from functools import lru_cache
from math import gcd


class OutOfTime(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise OutOfTime


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


# Search family: complex Lusztig type-1 A2, q a primitive 2*l-th root,
# TWO ordered factors, lambda=(a,b), a,b>=1, a+b=l-1, l in {3,4,5}.
# This is a finite counterexample search, not a reduction of the conjecture
# to this family. We use actual qualifying filtrations, not just characters.
#
# lambda is regular in the alcove immediately across the affine highest-root
# wall from the bottom alcove. Reflection gives mu=(a-1,b-1). The dominant
# lower linkage interval has just mu and lambda; the inverse-KL multiplicities
# for this length-one interval are one head in degree 0 and one mu in degree
# 1 (the off-diagonal KL polynomial is 1). We also check the actual radical,
# including simplicity of both layers. Strict reading: use the decreasing
# radical filtration itself, with no arbitrary shifts or inserted layers.
#
# Write W,V for the factors, R,S for their radicals. The tensor filtration is
# M=W*V, P=R*V + W*S, D=R*S, 0, where * denotes tensor product. D is a
# tensor product of Weyl modules, hence Weyl-filtered by the quantum tensor
# product theorem. Thus Ext^{>0}(D,nabla(nu))=0. There are only three columns:
# the ONLY possible higher differential is d2 out of Hom(D,nabla(nu)).
# No differential enters that spot. By the connecting homomorphism for
# 0 -> D -> P -> P/D -> 0, its E2 is the image of Hom(P,nabla) on D.
# Its Einfinity is the image of Hom(M,nabla) on D. Comparing these images
# tests E2=Einfinity for the ENTIRE selected case, not E1=Einfinity.
#
# By negative-Borel induction defining nabla, Hom(X,nabla(nu)) is the dual
# of X_nu / sum_{i,n>0} F_i^(n) X_{nu+n*alpha_i}. These are integral weight
# spaces, not K-eigenspaces modulo l. In characteristic zero F_i and F_i^(l)
# generate the simple divided powers (quantum Lucas). We work in the full
# category by this adjunction; no unverified Ext truncation is needed.


# Exact Q[q]/Phi_{2*l} arithmetic, coefficients in ascending order.
POLYS = {3: (1, -1, 1), 4: (1, 0, 0, 0, 1), 5: (1, -1, 1, -1, 1)}


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y))


def neg(x):
    return tuple(-a for a in x)


@lru_cache(maxsize=8192)
def mul(x, y):
    if x == ONE:
        return y
    if y == ONE:
        return x
    t = [0] * (2 * DEG - 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            t[i + j] += a * b
    for i in range(len(t) - 1, DEG - 1, -1):
        for j in range(DEG):
            t[i - DEG + j] -= t[i] * POLY[j]
    return tuple(t[:DEG])


def qp(n):
    return POW[n % (2 * L)]


@lru_cache(maxsize=2048)
def inv(x):
    require(x != ZERO, "division by zero")
    # Multiply the other Galois conjugates and divide by the rational norm.
    y = ONE
    for k in range(2, 2 * L):
        if gcd(k, 2 * L) == 1:
            z = ZERO
            for j, a in enumerate(x):
                z = plus(z, tuple(a * b for b in qp(k * j)))
            y = mul(y, z)
    norm = mul(x, y)
    require(not any(norm[1:]) and norm[0] != 0, "invalid field norm")
    return tuple(Fraction(a) / norm[0] for a in y)


def set_field(ell):
    global L, POLY, DEG, ZERO, ONE, POW, QINT
    mul.cache_clear()
    inv.cache_clear()
    Factor.divided.cache_clear()
    Factor.closed.cache_clear()
    factor.cache_clear()
    L = ell
    POLY = POLYS[L]
    DEG = len(POLY) - 1
    ZERO = (0,) * DEG
    ONE = (1,) + ZERO[1:]
    q = (0, 1) + ZERO[2:]
    POW = [ONE]
    for _ in range(1, 2 * L):
        POW.append(mul(POW[-1], q))
    require(mul(POW[-1], q) == ONE and qp(L) == neg(ONE), "bad root")
    QINT = [ZERO]
    for n in range(1, L):
        z = ZERO
        for j in range(n):
            z = plus(z, qp(n - 1 - 2 * j))
        QINT.append(z)
        require(z != ZERO, "unexpected zero quantum integer")


def put(v, key, value):
    z = plus(v[key], value) if key in v else value
    if z == ZERO:
        v.pop(key, None)
    else:
        v[key] = z


def axpy(dst, c, src):
    if c != ZERO:
        for j, x in src.items():
            tick()
            put(dst, j, mul(c, x))


def scaled(v, c):
    return {j: mul(c, x) for j, x in v.items()} if c != ZERO else {}


class Span:
    def __init__(self):
        self.rows = {}

    def add(self, original):
        v = original.copy()
        while v:
            tick()
            p = min(v)
            if p not in self.rows:
                row = scaled(v, inv(v[p]))
                self.rows[p] = row
                return row
            axpy(v, neg(v[p]), self.rows[p])
        return None

    def remainder(self, original):
        v = original.copy()
        for p in sorted(self.rows):
            tick()
            if p in v:
                axpy(v, neg(v[p]), self.rows[p])
        return v


def dependencies(columns):
    piv = {}
    for j, col in enumerate(columns):
        tick()
        v, expr = col.copy(), {j: ONE}
        while v:
            tick()
            p = min(v)
            if p not in piv:
                c = inv(v[p])
                piv[p] = scaled(v, c), scaled(expr, c)
                break
            c = neg(v[p])
            row, old = piv[p]
            axpy(v, c, row)
            axpy(expr, c, old)
        else:
            yield expr


def shift(w, i, n):
    if i == 0:
        return w[0] + 2 * n, w[1] - n
    return w[0] - n, w[1] + 2 * n


def dim(w):
    a, b = w
    return (a + 1) * (b + 1) * (a + b + 2) // 2


def move(x, src, dst, n):
    z = list(x)
    z[src] -= n
    z[dst] += n
    return tuple(z)


# Realize Delta(a,b) as the highest-generated submodule of
# Sym_q^a(3) tensor diagram-twist(Sym_q^b(3)). The dimensions are checked:
# the universal highest-weight surjection is therefore an isomorphism.
# Each symmetric-power basis is the divided monomial basis. No tensor-word
# basis of an iterated fundamental tensor power is ever constructed.
def ambient(v, i, up):
    out = {}
    j = 1 - i
    for (x, y), c in v.items():
        tick()
        h, k = x[i] - x[i + 1], y[j] - y[j + 1]
        s, t = (i + 1, i) if up else (i, i + 1)
        u, z = (j + 1, j) if up else (j, j + 1)
        if x[s]:
            f = mul(QINT[x[t] + 1], ONE if up else qp(-k))
            put(out, (move(x, s, t, 1), y), mul(c, f))
        if y[u]:
            f = mul(QINT[y[z] + 1], qp(h) if up else ONE)
            put(out, (x, move(y, u, z, 1)), mul(c, f))
    return out


def generated(w, top):
    spaces, todo = {}, deque()

    def insert(weight, v):
        if v:
            if weight not in spaces:
                spaces[weight] = Span()
            row = spaces[weight].add(v)
            if row is not None:
                todo.append((weight, row))

    insert(w, top)
    while todo:
        tick()
        weight, v = todo.popleft()
        for i in (0, 1):
            insert(shift(weight, i, -1), ambient(v, i, False))
    return spaces


def qchoose(n, k):
    # Only for a single symmetric power, so n < l.
    z = ONE
    for j in range(1, k + 1):
        z = mul(z, mul(QINT[n - j + 1], inv(QINT[j])))
    return z


class Factor:
    def __init__(self, a, b):
        self.top, self.mu = (a, b), (a - 1, b - 1)
        require(a >= 1 and b >= 1 and a + b == L - 1, "wrong alcove")
        high = {((a, 0, 0), (b, 0, 0)): ONE}
        W = generated(self.top, high)
        require(sum(len(x.rows) for x in W.values()) == dim(self.top),
                "Weyl dimension mismatch")
        # No E_i^(l) or F_i^(l) acts inside this ambient module: at most
        # a+b=l-1 entries can be moved in one simple-root direction.
        block = list(W[self.mu].rows.values())
        cols = ({(i, s): c for i in (0, 1)
                 for s, c in ambient(v, i, True).items()} for v in block)
        ker = list(dependencies(cols))
        require(len(ker) == 1, "radical highest line not unique")
        line = {}
        for j, c in ker[0].items():
            axpy(line, c, block[j])
        R = generated(self.mu, line)
        require(sum(len(x.rows) for x in R.values()) == dim(self.mu),
                "bottom Weyl dimension mismatch")

        self.vec, self.wt, self.by, self.chart, self.rad = [], [], {}, {}, set()
        for w in sorted(W):
            tick()
            base = Span()
            chart = self.chart[w] = {}
            self.by[w] = []
            for radical, space in ((True, R.get(w)), (False, W[w])):
                if space is None:
                    continue
                for p in sorted(space.rows):
                    tick()
                    v = space.rows[p]
                    if radical:
                        require(not W[w].remainder(v), "radical not in Weyl module")
                    row = base.add(v)
                    if row is not None:
                        j = len(self.vec)
                        chart[min(row)] = j
                        self.vec.append(row)
                        self.wt.append(w)
                        self.by[w].append(j)
                        if radical:
                            self.rad.add(j)
        require(len(self.rad) == dim(self.mu), "missing radical coordinates")
        self.check_layers()

    def coords(self, w, original):
        v, out = original.copy(), {}
        while v:
            tick()
            p = min(v)
            j = self.chart[w][p]
            c = out[j] = v[p]
            axpy(v, neg(c), self.vec[j])
        return out

    def check_layers(self):
        # Both modules are cyclic on their highest line. Any proper nonzero
        # submodule would contain a highest vector not on that line.
        for radical, highest in ((True, self.mu), (False, self.top)):
            for w, ids in self.by.items():
                tick()
                cols = []
                for j in ids:
                    tick()
                    if (j in self.rad) != radical:
                        continue
                    col = {}
                    for i in (0, 1):
                        z = self.coords(shift(w, i, 1), ambient(self.vec[j], i, True))
                        for h, c in z.items():
                            if radical:
                                require(h in self.rad, "unstable radical")
                            if radical or h not in self.rad:
                                col[i, h] = c
                    cols.append(col)
                require(sum(1 for _ in dependencies(cols)) == int(w == highest),
                        "layer failed simplicity check")
        # W has simple quotient and is highest-generated, so R is its unique
        # maximal submodule: a proper submodule cannot contain the top line.

    @lru_cache(maxsize=2048)
    def divided(self, j, i, n):
        if n >= L:
            return {}
        v = self.vec[j]
        for k in range(1, n + 1):
            tick()
            v = scaled(ambient(v, i, False), inv(QINT[k]))
            if not v:
                return {}
        return self.coords(shift(self.wt[j], i, -n), v)

    @lru_cache(maxsize=2048)
    def closed(self, j, i, n):
        # Independent verifier action: closed Gaussian-binomial action on
        # monomials instead of iterating ambient F and dividing by [n]!.
        if n >= L:
            return {}
        out = {}
        h = 1 - i
        for (x, y), c in self.vec[j].items():
            tick()
            for s in range(max(0, n - x[i]), min(n, y[h]) + 1):
                tick()
                r = n - s
                t = qp(r * (s - y[h] + y[h + 1]))
                t = mul(t, mul(qchoose(x[i + 1] + r, r),
                               qchoose(y[h + 1] + s, s)))
                key = move(x, i, i + 1, r), move(y, h, h + 1, s)
                put(out, key, mul(c, t))
        return self.coords(shift(self.wt[j], i, -n), out)


@lru_cache(maxsize=6)
def factor(a, b):
    return Factor(a, b)


def slice_ids(A, B, w, mode):
    # Stream a SINGLE integral weight slice of a fixed binary tensor product.
    for u, ids in A.by.items():
        tick()
        other = B.by.get((w[0] - u[0], w[1] - u[1]), ())
        for j in ids:
            for k in other:
                tick()
                left, right = j in A.rad, k in B.rad
                if (mode == "M" or (mode == "L" and left)
                        or (mode == "R" and right) or (mode == "D" and left and right)
                        or (mode == "P" and (left or right))):
                    yield j, k


def lowering(A, B, j, k, i, n):
    col = {}
    # Delta F = F tensor K^{-1} + 1 tensor F.
    for r in range(max(0, n - L + 1), min(n, L - 1) + 1):
        tick()
        s = n - r
        power = qp(r * (s - B.wt[k][i]))
        for x, v in A.divided(j, i, r).items():
            for y, z in B.divided(k, i, s).items():
                put(col, (x, y), mul(power, mul(v, z)))
    return col


def killed(A, B, nu, mode, d):
    rel = Span()
    for i in (0, 1):
        for n in (1, L):
            for j, k in slice_ids(A, B, shift(nu, i, n), mode):
                tick()
                rel.add(lowering(A, B, j, k, i, n))
    return list(dependencies(rel.remainder({key: ONE}) for key in d))


def defect(A, B, nu):
    # K_X is the kernel from the RAW weight space D_nu into the coinvariants
    # of X. Restrictions of Hom(X,nabla) are exactly its annihilator. A pair
    # of maps on R*V and W*S glues on P iff the restrictions agree on D.
    d = list(slice_ids(A, B, nu, "D"))
    if not d:
        return 0
    both, whole = Span(), Span()
    for v in killed(A, B, nu, "M", d):
        whole.add(v)
    for mode in ("L", "R"):
        for v in killed(A, B, nu, mode, d):
            tick()
            require(not whole.remainder(v), "inconsistent restriction kernels")
            both.add(v)
    return len(whole.rows) - len(both.rows)


def direct_maps(A, B, nu, mode):
    # Direct definition-level verification: solve the B^- equivariance
    # equations defining maps to Ind_{B^-}^U(k_nu), on P ITSELF or M.
    # Use all simple divided powers, independent monomial actions, and
    # back-substitution on functional values. Do not use the gluing formula,
    # the coinvariant kernels, or the (1,l) generator shortcut.
    variables = list(slice_ids(A, B, nu, mode))
    eq = {}
    for i in (0, 1):
        for n in range(1, 2 * (L - 1) + 1):
            tick()
            for j, k in slice_ids(A, B, shift(nu, i, n), mode):
                tick()
                row = {}
                for s in range(n + 1):
                    tick()
                    r = n - s
                    first = A.closed(j, i, r)
                    if not first:
                        continue
                    t = qp(-r * B.wt[k][i] + r * s)
                    for y, cy in B.closed(k, i, s).items():
                        for x, cx in first.items():
                            put(row, (x, y), mul(cx, mul(t, cy)))
                require(all(h in variables for h in row), "invalid verification slice")
                while row:
                    tick()
                    p = max(row)
                    if p not in eq:
                        eq[p] = scaled(row, inv(row[p]))
                        break
                    axpy(row, neg(row[p]), eq[p])
    for h in variables:
        tick()
        if h in eq:
            continue
        f = {h: ONE}
        for p in sorted(eq):
            tick()
            value = ZERO
            for key, c in eq[p].items():
                if key in f:
                    value = plus(value, mul(c, f[key]))
            if value != ZERO:
                f[p] = neg(value)
        yield {key: c for key, c in f.items()
               if key[0] in A.rad and key[1] in B.rad}


def verify(A, B, nu, expected):
    extendible, cycles = Span(), Span()
    for v in direct_maps(A, B, nu, "M"):
        tick()
        extendible.add(v)
    survivor = None
    for v in direct_maps(A, B, nu, "P"):
        tick()
        cycles.add(v)
        if survivor is None and extendible.remainder(v):
            survivor = v
    for v in extendible.rows.values():
        tick()
        require(not cycles.remainder(v), "direct edge images not nested")
    e2, einf = len(cycles.rows), len(extendible.rows)
    require(survivor is not None and e2 - einf == expected and expected > 0,
            "direct verification did not confirm the differential")
    return {
        "type": "A2",
        "field": "C",
        "q": "exp(pi*i/%d)" % L,
        "ordered_Weyl_highest_weights": [A.top, B.top],
        "costandard_highest_weight": nu,
        "filtration": "decreasing tensor product of the two radical filtrations",
        "E2_minus2_2_dimension": e2,
        "Einfinity_minus2_2_dimension": einf,
        "rank_d2_from_minus2_2": expected,
        "edge_map_coordinates": [
            [j, k, [str(a) for a in c]] for (j, k), c in sorted(survivor.items())
        ],
        "coordinate_convention": (
            "Functional on the nu weight space of D in this script's adapted "
            "factor bases; entries are [left ID,right ID,ascending q coefficients]."
        ),
    }


def targets(A, B):
    # Outside the dominant root-order downset of the top of D the only
    # possible d2 source is zero. Enumerate the potentially relevant targets.
    x, y = A.mu[0] + B.mu[0], A.mu[1] + B.mu[1]
    for total in range(x + y, -1, -1):
        for u in range(total + 1):
            tick()
            v = total - u
            m, n = 2 * (x - u) + y - v, x - u + 2 * (y - v)
            if min(m, n) >= 0 and m % 3 == n % 3 == 0:
                yield u, v


def nonprojective_by_dimension(n):
    # Necessary projectivity divisibility, used only in the safe direction.
    # Evaluation St^* tensor St tensor X -> X is epic. Its source is free
    # over the small negative part: St^* is Steinberg, free of rank one
    # there, and a negative-Borel weight flag of the remaining tensorand
    # gives successive free twists. For projective X the epi would split;
    # the small negative part is local of PBW dimension l^3.
    return n % (L ** 3) != 0


def main():
    global DEADLINE
    completed = []
    witness = None
    verifying = False
    try:
        # Fixed rank and arity: this small schedule is quadratic in the number
        # of allowed single weights, not a catalogue of arbitrary tuples.
        jobs = []
        for ell in (3, 4, 5):
            for a in range(1, ell - 1):
                for c in range(1, ell - 1):
                    tick()
                    b, d = ell - 1 - a, ell - 1 - c
                    jobs.append((dim((a, b)) * dim((c, d)), ell, a, b, c, d))
        current = None
        for cost, ell, a, b, c, d in sorted(jobs):
            tick()
            if ell != current:
                set_field(ell)
                current = ell
            if not all(nonprojective_by_dimension(n)
                       for n in (dim((a, b)), dim((c, d)), cost)):
                continue
            A, B = factor(a, b), factor(c, d)
            require((a + c - 2, b + d - 2) ==
                    (A.mu[0] + B.mu[0], A.mu[1] + B.mu[1]), "bad tensor bottom")
            for nu in targets(A, B):
                tick()
                if not nonprojective_by_dimension(dim(nu)):
                    continue
                result = defect(A, B, nu)
                if result:
                    verifying = True
                    DEADLINE = START + 887.0
                    witness = verify(A, B, nu, result)
                completed.append((ell, a, b, c, d, *nu))
                if witness is not None:
                    break
            if witness is not None:
                break
        if witness is None:
            status = "none_found"
            note = "All listed two-factor cases degenerated at E2."
        else:
            status = "counterexample"
            note = "A directly verified edge map extends to the first filtration submodule but not to the full tensor source."
    except OutOfTime:
        witness = None
        status = "error" if verifying else "none_found"
        note = ("Time expired during independent verification of a candidate."
                if verifying else "The time cutoff was reached after the listed cases.")
    except Exception as exc:
        status, witness = "error", None
        note = "Computation stopped on %s: %s." % (type(exc).__name__, exc)
    checked = (
        "Completed A2 cases (l,a,b,c,d,u,v), q=exp(pi*i/l), ordered Weyl "
        "weights (a,b),(c,d), target nabla(u,v), tensor radical filtration: "
        + json.dumps(completed, separators=(",", ":"))
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
