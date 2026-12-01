```python
import sys
import time

sys.dont_write_bytecode = True
DEADLINE = time.monotonic() + 850  # Leave time to unwind and print the result.

import json
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb


class SearchLimit(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise SearchLimit("The wall-time guard stopped the search.")


def timed(items):
    for item in items:
        tick()
        yield item


def bounded(a):
    if max(a.numerator.bit_length(), a.denominator.bit_length()) > 4096:
        raise SearchLimit("The exact-coefficient size guard stopped the search.")
    return a


def systems(n, remaining, prefix=()):
    """Stream triangular systems with exactly 'remaining' more nonzero images."""
    tick()
    i = len(prefix)
    if remaining == 0:
        yield prefix + (None,) * (n - i)
        return
    if n - i > remaining:
        yield from systems(n, remaining, prefix + (None,))
    if n - i >= remaining:
        for pair in timed(combinations_with_replacement(range(i), 2)):
            yield from systems(n, remaining - 1, prefix + (pair,))


def divisors(rules):
    # Strict denominator reading: exhibit a coordinate s for which s/D(s)
    # actually has a pole at pi, not a fraction with a cancellable pi.
    # This searches a subfamily; it does not assume all slices are coordinates.
    for p, image in timed(enumerate(rules)):
        if image is not None:
            continue
        for s, a in timed(enumerate(rules)):
            if (a is not None and p in a and rules[a[0]] is None
                    and rules[a[1]] is None):
                yield p, s
                break


# A monomial is a sorted word of variable indices. Missing coefficients are zero.
def derivative(rules, f):
    out = {}
    for w, c in timed(f.items()):
        for j, i in timed(enumerate(w)):
            a = rules[i]
            if a is not None:
                v = tuple(sorted(w[:j] + w[j + 1:] + a))
                out[v] = bounded(out.get(v, 0) + c)
    return {w: c for w, c in timed(out.items()) if c}


def residue(f, p):
    return {w: c for w, c in timed(f.items()) if p not in w}


def tag(k, f):
    return {(k, w): c for w, c in timed(f.items())}


def part(z, k):
    return {w: c for (i, w), c in timed(z.items()) if i == k}


def eliminate(table, z, floor, budget):
    """Eliminate largest pivots. With budget=None this is a membership query."""
    while z:
        tick()
        k = max(z)
        if k[0] < floor:
            break
        a = z[k]
        row = table.get(k)
        if row is None:
            if budget is None:
                break
            budget[0] += len(z)
            if budget[0] > 100_000:
                raise SearchLimit("The per-case sparse-entry guard stopped the search.")
            for j in timed(z):
                z[j] = bounded(Fraction(z[j], a))
            table[k] = z
            return {}
        for j, b in timed(row.items()):
            v = bounded(z.get(j, 0) - a * b)
            if v:
                z[j] = v
            else:
                z.pop(j, None)
    return z


def plinth_table(rules, p, d, budget):
    # Columns are (D^2 m, red Dm). Their span in the zero first block
    # is exactly the reduced global plinth in degree d.
    table = {}
    for m in timed(combinations_with_replacement(range(len(rules)), d - 1)):
        dm = derivative(rules, {m: 1})
        z = tag(1, derivative(rules, dm))
        z.update(tag(0, residue(dm, p)))
        eliminate(table, z, 0, budget)
    return table


def separator(table, remainder):
    # Set one free dual coordinate to 1, all other free coordinates to 0.
    # Solve pivot coordinates in increasing order to annihilate every column.
    f = {max(remainder): 1}
    for k in timed(sorted(table)):
        a = 0
        for j, b in timed(table[k].items()):
            if j in f:
                a = bounded(a - b * f[j])
        if a:
            f[k] = a
    return part(f, 1), part(f, 0)


def search_case(rules, p, d):
    if d == 1 or all(a is None or p in a for a in rules):
        return None  # The residual image in this degree is zero.

    n = len(rules)
    join, budget, left = {}, [0], None
    # Solve D(u)=0 and red(u)-delta(h)=0 simultaneously. Blocks 3 and 2
    # are the equations; blocks 1 and 0 retain the actual polynomials u,h.
    # Each dependent column gives a kernel relation, and these span the
    # whole relation space. In particular we use red(ker D), not ker(delta).
    for side in timed((0, 1)):
        degree = d if side else d - 1
        for m in timed(combinations_with_replacement(range(n), degree)):
            if not side and p in m:
                continue
            dm = derivative(rules, {m: 1})
            if side:
                z = tag(3, dm)
                if p not in m:
                    z[2, m] = 1
            else:
                z = {(2, w): -a for w, a in timed(dm.items()) if p not in w}
            z[side, m] = 1
            relation = eliminate(join, z, 2, budget)
            if not side or not relation:
                continue
            u = part(relation, 1)
            v = residue(u, p)
            if not v:
                continue
            if left is None:
                left = plinth_table(rules, p, d, budget)
            r = eliminate(left, tag(0, v), 0, None)
            if r:
                a, b = separator(left, r)
                return u, part(relation, 0), v, a, b
    return None


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def verify(rules, p, s, d, solution):
    # Independent verifier: exponent vectors, the power rule, stars-and-bars
    # enumeration, and direct certificate identities. No echelon code is used.
    n = len(rules)
    require(3 <= n <= 5 and 1 <= d <= 10, "invalid search parameters")
    require(0 <= p < n and 0 <= s < n and p != s, "invalid divisor or slice")
    for i, a in timed(enumerate(rules)):
        require(a is None or (len(a) == 2 and 0 <= a[0] <= a[1] < i),
                "nontriangular or nonquadratic rule")
    # Thus A=Q[x0,...] is a characteristic-zero domain and D is locally
    # nilpotent: weights 3^i strictly decrease under every replacement.
    # The coordinate x_p is prime since its quotient is a polynomial ring.
    require(rules[p] is None, "divisor is not invariant")

    def convert(poly, degree, in_quotient=False):
        out = {}
        for w, c in timed(poly.items()):
            require(c and len(w) == degree and tuple(sorted(w)) == w
                    and all(0 <= i < n for i in w)
                    and (not in_quotient or p not in w), "invalid certificate term")
            out[tuple(w.count(i) for i in range(n))] = c
        return out

    def diff(poly):
        out = {}
        for e, c in timed(poly.items()):
            for i, a in timed(enumerate(rules)):
                if e[i] and a is not None:
                    t = list(e)
                    t[i] -= 1
                    t[a[0]] += 1
                    t[a[1]] += 1
                    key = tuple(t)
                    out[key] = bounded(out.get(key, 0) + e[i] * c)
        return {e: c for e, c in timed(out.items()) if c}

    def red(poly):
        return {e: c for e, c in timed(poly.items()) if e[p] == 0}

    def pair(functional, poly):
        total = 0
        for e, c in timed(poly.items()):
            total = bounded(total + functional.get(e, 0) * c)
        return total

    ds = diff({tuple(int(i == s) for i in range(n)): 1})
    require(ds and not red(ds) and not diff(ds), "uncertified local slice pole")

    u, h, v, a, b = solution
    u, h, v = convert(u, d), convert(h, d - 1, True), convert(v, d, True)
    a, b = convert(a, d + 1), convert(b, d, True)
    require(v and not diff(u) and red(u) == v, "class lacks its invariant lift")
    require(red(diff(h)) == v, "class lacks its residual primitive")
    require(pair(b, v) != 0, "functional does not separate the class")

    # Any global lift would be D(g) with D^2(g)=0 and red(D(g))=v.
    # D raises ordinary degree by one and reduction is graded, so g_{d-1}
    # would satisfy both conditions. Test the dual identity on its whole
    # monomial basis: appending (0,v) must increase the column rank by one.
    slots = d - 1 + n - 1
    for bars in timed(combinations(range(slots), n - 1)):
        cuts = (-1,) + bars + (slots,)
        e = tuple(cuts[i + 1] - cuts[i] - 1 for i in range(n))
        dg = diff({e: 1})
        require(pair(a, diff(dg)) + pair(b, red(dg)) == 0,
                "functional does not annihilate every global column")


def encode(poly):
    return [[str(c), w] for w, c in timed(sorted(poly.items()))]


def main():
    done, last = 0, None

    def result(status, note, witness=None):
        checked = (
            f"First {done} completed eligible (n,d,D,pi) cases over Q, "
            "3<=n<=5, 1<=d<=10, ordered by (cost,n,d,number of nonzero rules,"
            "D,pi). Cost is zero for d=1, otherwise the sum of the numbers of "
            "degree d-1,d,d+1 monomials in n variables. D is ordered by its "
            "generator-image tuple, zero before lexicographic nondecreasing "
            "pairs of earlier variable indices. Eligible pi are invariant "
            "coordinates dividing a nonzero coordinate image D(s) with D^2(s)=0, "
            "once per pi. Last [n,d,D,pi] (zero rule=null): "
            + json.dumps(last, separators=(",", ":"))
        )
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        blocks = []
        for n in timed(range(3, 6)):
            for d in timed(range(1, 11)):
                cost = sum(comb(n + k - 1, k) for k in (d - 1, d, d + 1))
                blocks.append((0 if d == 1 else cost, n, d))

        for _, n, d in timed(sorted(blocks)):
            for weight in timed(range(1, n)):
                for rules in timed(systems(n, weight)):
                    for p, s in timed(divisors(rules)):
                        sol = search_case(rules, p, d)
                        if sol is not None:
                            verify(rules, p, s, d, sol)
                            u, h, v, a, b = sol
                            witness = {
                                "ring": f"Q[x0,...,x{n - 1}]",
                                "generator_images_factor_indices_or_null": rules,
                                "pi_index": p, "slice_numerator_index": s, "degree": d,
                                "term_encoding": "[rational coefficient, variable-index word]",
                                "invariant": encode(u), "quotient_primitive": encode(h),
                                "residual_class": encode(v),
                                "covector_on_D_squared": encode(a),
                                "covector_on_reduced_D": encode(b),
                            }
                        done += 1
                        last = (n, d, rules, p)
                        if sol is not None:
                            return result("counterexample",
                                          "The verified covectors annihilate every global "
                                          "column but separate the residual class.", witness)
        return result("none_found", "The stated finite search range was exhausted.")
    except SearchLimit as exc:
        return result("none_found", str(exc))
    except Exception as exc:
        return result("error", f"{type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
