```python
import sys
sys.dont_write_bytecode = True

from time import monotonic
DEADLINE = monotonic() + 870

import json
from fractions import Fraction as F
from math import comb


class TimeUp(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise TimeUp


def require(condition, message):
    if not condition:
        raise ValueError(message)


# Sparse Laurent polynomials in (h,z,y,x,p,q) = (a0,a1,a2,a3,a4,a5).
# Products are accumulated term by term; there is no polynomial cache.
ZERO_EXP = (0,) * 6
H_EXP = (1, 0, 0, 0, 0, 0)


def M(c=1, *, h=0, z=0, y=0, x=0, p=0, q=0):
    return {(h, z, y, x, p, q): F(c)} if c else {}


def put(g, e, c):
    c += g.get(e, 0)
    if c:
        g[e] = c
    else:
        g.pop(e, None)


def add(*polys):
    out = {}
    for g in polys:
        for e, c in g.items():
            tick()
            put(out, e, c)
    return out


def mul(a, b):
    out = {}
    for e, c in a.items():
        tick()
        for f, d in b.items():
            tick()
            put(out, tuple(i + j for i, j in zip(e, f)), c * d)
    return out


def power(g, n):
    out = M()
    for _ in range(n):
        tick()
        out = mul(out, g)
    return out


# Fix the suggested base-kernel convention, NOT the full six-variable kernel.
# Strict comparison: same D, actual slice, coefficient ring and uniformizers;
# both pole elements must be monic generators of the same localized invariant
# line, with actual poles at both primes. No equivalence modulo translations
# is imposed by the question.
#
# For B=Q[z,y,x,p,q], let U=2qy-x^2, V=2pz-y^2, C=Q[p,q,U,V].
# B[1/(pq)]=C[1/(pq)][x] and D=pq*d/dx there. In fact B^D=C:
# modulo p the images q,2qy-x^2,-y^2 are algebraically independent,
# and modulo q so are p,-x^2,2pz-y^2. Thus a numerator in C divisible
# by p (or q) in B is already divisible there in C; strip denominators.
# In particular p,q are height-one primes, with the coefficient fields below.
def canonical_numerator():
    U = add(M(2, q=1, y=1), M(-1, x=2))
    V = add(M(2, p=1, z=1), M(-1, y=2))

    def integral(k):
        # Integral from 0 to x of (U+t^2)^k dt, holding U fixed.
        out = {}
        for j in range(k + 1):
            tick()
            term = M(F(comb(k, j), 2*j + 1), x=2*j + 1)
            out = add(out, mul(term, power(U, k-j)))
        return out

    # Along the slice coordinate x, dh/dx = zy/(pq),
    # y=(U+x^2)/(2q), z=(V+y^2)/(2p). Subtract its primitive to
    # project h to x=0. The numerator below has denominator 16*p^2*q^4.
    # This change from h to W is monic affine; the localized kernel is
    # C[1/(pq)][W], unchanged by adding any element of C[1/(pq)].
    return add(M(16, h=1, p=2, q=4),
               mul(M(-4, q=2), mul(V, integral(1))),
               mul(M(-1), integral(3)))


def field_degree(r, axis):
    if axis == 5:
        # L_q=Q(p,-x^2,2pz-y^2); adjoining x is quadratic. Its
        # nonidentity automorphism sends x to -x.
        odd = False
        for h, z, y, x, p, q in r:
            tick()
            require(h == z == y == q == 0 and x >= 0,
                    "residue is outside the expected quadratic presentation")
            odd |= bool(x % 2)
        return 2 if odd else 1

    # L_p=Q(q,U,y^2). First adjoin y, then x with x^2=2qy-U.
    # Both steps are quadratic: q,U,y are independent, and 2qy-U
    # has a simple zero as a polynomial in U. Write r=A+xB in this tower.
    # The otherwise unused h slot now denotes the indeterminate U.
    x_squared = add(M(2, q=1, y=1), M(-1, h=1))
    parts = [{}, {}]
    for (h, z, y, x, p, q), c in r.items():
        tick()
        require(h == z == p == 0 and min(x, y) >= 0,
                "residue is outside the expected quartic presentation")
        k, parity = divmod(x, 2)
        term = mul(M(c, y=y, q=q), power(x_squared, k))
        parts[parity] = add(parts[parity], term)
    A, B = parts

    def fixed(g):
        for e in g:
            tick()
            if e[2] % 2:  # y -> -y at fixed q,U
                return False
        return True

    if not B:
        return 1 if fixed(A) else 2
    # The minimal polynomial over L_p(y) is T^2-2AT+A^2-x^2*B^2.
    # If not fixed, its distinct conjugate is coprime to it over L_p(y),
    # so both quadratic factors are required over L_p.
    if not fixed(A):
        return 4
    norm = add(mul(A, A), mul(M(-1), mul(x_squared, mul(B, B))))
    return 2 if fixed(norm) else 4


def evaluate(base_num, i=0, j=0):
    ep, eq = max(2, i), max(4, j)
    num = mul(base_num, M(p=ep-2, q=eq-4))
    if i:
        num = add(num, M(16, p=ep-i, q=eq), M(16, p=ep, q=eq-j))

    result = {}
    for axis, order, divide, other in (
        (4, ep, M(p=-1), M(F(1, 16), q=-eq)),
        (5, eq, M(q=-1), M(F(1, 16), p=-ep)),
    ):
        g = num
        while order > 0:
            tick()
            face = {}
            for e, c in g.items():
                tick()
                if e[axis] == 0:
                    face[e] = c
            if face:
                break
            g = mul(g, divide)
            order -= 1
        require(order > 0, "claimed denominator prime is not a pole")
        r = mul(face, other)  # cancel only this uniformizer, then reduce
        result[axis] = (order, r, field_degree(r, axis))
    return result


# Independent verification: use the defining derivation and finite Taylor
# sum, not the primitive or its common denominator.
def D(g):
    out = {}
    for e, c in g.items():
        tick()
        for i in range(4):
            if e[i]:
                f = list(e)
                f[i] -= 1
                f[i+1] += 1
                f[i+2] += 1
                put(out, tuple(f), c * e[i])
    return out


def rank_certificate(r, axis):
    # Independent degree calculation from linear independence of powers.
    # The respective monic relations for x are
    # (x^2+U)^2+4q^2 V=0 and x^2+U=0. Thus the power bases are free
    # over the parameter rings with the other uniformizer inverted.
    # A full-rank specialization certifies generic full rank, never the
    # converse. A deficient specialization is NOT used to infer a degree.
    if len(r) == 1 and ZERO_EXP in r:
        return 1
    n = 4 if axis == 4 else 2
    v = [F(0)] * n
    for (h, z, y, x, p, q), c in r.items():
        tick()
        if axis == 4:
            # q=1,U=0,V=-1/2: x=t, y=t^2/2, t^4=2.
            require(h == z == p == 0 and min(x, y) >= 0,
                    "invalid quartic certificate input")
            k, b = divmod(x + 2*y, n)
            v[b] += c * F(2**k, 2**y)
        else:
            # p=1,U=-2,V=0: x=t, t^2=2.
            require(h == z == y == q == 0 and x >= 0,
                    "invalid quadratic certificate input")
            k, b = divmod(x, n)
            v[b] += c * 2**k

    rows = []
    a = [F(1)] + [F(0)] * (n-1)
    for _ in range(n):
        tick()
        rows.append(a)
        b = [F(0)] * n
        for i in range(n):
            for j in range(n):
                tick()
                k = i+j
                b[k % n] += a[i] * v[j] * (2 if k >= n else 1)
        a = b

    for j in range(n):
        tick()
        pivot = next((k for k in range(j, n) if rows[k][j]), None)
        require(pivot is not None, "specialized powers did not certify the degree")
        rows[j], rows[pivot] = rows[pivot], rows[j]
        for k in range(j+1, n):
            tick()
            c = rows[k][j] / rows[j][j]
            for b in range(j, n):
                rows[k][b] -= c * rows[j][b]
    return n


def rho(data):
    return max(data[4][2], data[5][2])


def verify(i, j, baseline, translated):
    f = M(p=1, q=1)
    require(D(M(x=1)) == f and not D(f), "local slice check failed")
    # Weights (7,4,2,1,0,0) drop by one under each nonzero generator
    # derivative, proving local nilpotence on the whole polynomial ring.
    w, term, k, c = {}, M(h=1), 0, F(1)
    while term:
        tick()
        require(k <= 7, "Taylor sum exceeded its nilpotence bound")
        w = add(w, mul(term, M(c, x=k, p=-k, q=-k)))
        term = D(term)
        k += 1
        c = -c / k

    maxima = []
    for u, claimed in ((w, baseline),
                       (add(w, M(p=-i), M(q=-j)), translated)):
        tick()
        require(not D(u) and u.get(H_EXP) == 1, "invariance or monicity failed")
        for e in u:
            tick()
            require((e[0] == 0 or e == H_EXP) and min(e[:4]) >= 0,
                    "not a monic line coordinate localized only at p,q")
        direct = {}
        for axis in (4, 5):
            least, leading = 0, {}
            for e, coeff in u.items():
                tick()
                if e[axis] < least:
                    least, leading = e[axis], {}
                if e[axis] == least:
                    v = list(e)
                    v[axis] = 0
                    leading[tuple(v)] = coeff
            require(least < 0 and leading, "missing pole in direct Laurent expansion")
            direct[axis] = (-least, leading, rank_certificate(leading, axis))
        require(direct == claimed, "independent orders, residues or degrees disagree")
        maxima.append(rho(direct))
    require(maxima[0] != maxima[1], "the independently computed maxima agree")


def choice(name, data):
    out = {"u": name, "rho": rho(data)}
    for axis, prime in ((4, "p"), (5, "q")):
        order, r, degree = data[axis]
        terms = []
        for e, c in sorted(r.items()):
            tick()
            terms.append([str(c), list(e)])
        out[prime] = {"pole_order": order, "residue_terms": terms, "degree": degree}
    return out


def run():
    witness, count, baseline_done = None, 0, False
    status, note = "none_found", "All compared maxima agreed."
    try:
        num = canonical_numerator()
        baseline = evaluate(num)
        baseline_done = True
        # Stream by common-denominator degree, then translation cost.
        for cost in range(6, 9):
            tick()
            for weight in range(2, 9):
                tick()
                for i in range(1, 4):
                    tick()
                    j = weight-i
                    if not (1 <= j <= 5 and max(2, i) + max(4, j) == cost):
                        continue
                    data = evaluate(num, i, j)
                    count += 1
                    if witness is None and rho(data) != rho(baseline):
                        verify(i, j, baseline, data)
                        witness = {
                            "ground_field": "Q",
                            "variables": ["a0", "a1", "a2", "a3", "p=a4", "q=a5"],
                            "D_on_variables": ["a1*a2", "a2*a3", "a3*p", "p*q", "0", "0"],
                            "local_slice": "a3", "slice_after_localization": "a3/(p*q)",
                            "L_p": "Q(q,2*q*a2-a3^2,-a2^2)",
                            "L_q": "Q(p,-a3^2,2*p*a1-a2^2)",
                            "W": "sum_{k=0}^7 (-a3/(p*q))^k D^k(a0)/k!",
                            "residue_encoding": "[rational coefficient, exponents in variable order]",
                            "choices": [choice("W", baseline),
                                        choice(f"W+p^(-{i})+q^(-{j})", data)],
                        }
        require(count == 15, "incomplete grid traversal")
    except TimeUp:
        note = "The wall-time guard stopped the search before the grid was complete."
    except (ValueError, ArithmeticError, MemoryError) as exc:
        status, witness = "error", None
        note = f"Exact computation failed ({type(exc).__name__}): {exc}."
    if witness is not None:
        status = "counterexample"
        note = "With the base-kernel fields fixed, changing only the monic pole generator changes the maximum."
    checked = (
        f"N=5, base-kernel convention, canonical W fully evaluated: {baseline_done}; "
        f"compared the first {count}/15 translations W+p^(-i)+q^(-j) to W for "
        "1<=i<=3, 1<=j<=5 in ascending (max(2,i)+max(4,j),i+j,i) order"
    )
    return {"status": status, "checked": checked, "witness": witness, "note": note}


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")))
```
