```python
import time

START = time.monotonic()
DEADLINE = START + 820
import json
from functools import lru_cache

MAX_LENGTH = 64
MAX_ALCOVES = 4096                 # Per type
MAX_CACHED_TERMS = 1_000_000       # Per type, across all canonical columns
MAX_VECTOR_TERMS = 200_000
MAX_BITS = 2048
UNKNOWN, WALL = -2, -1
IDENTITY = (1, 0, 0, 1, 0, 0)

# Strict reading: ordinary equal-parameter, finite-sign-induced Hecke module
# of the affine Weyl group, not the extended group or a p-canonical basis.
# Dominant means the open alcove is in the finite dominant chamber. We check
# every A <= B, including the wall strips: rho+C is evidence, not a hypothesis.
# The variable is w in H_s + w, not q = w^2.
#
# Coordinates are the two finite simple-root evaluations. The fundamental
# alcove has x,y > 0 and h1*x+h2*y < 1, with (h1,h2) the highest root.
# Each map is (a,b,c,d,p,q): (x,y) -> (a*x+b*y+p,c*x+d*y+q).
# Entries below: type, finite Cartan off-diagonal magnitude k, affine
# reflection, and Coxeter orders (m01,m02,m12). In rank two |Phi+| = m12.
TYPES = (
    ("A2", 1, (0, -1, -1, 0, 1, 1), (3, 3, 3)),
    ("B2", 2, (-1, -1, 0, 1, 1, 0), (4, 2, 4)),
    ("G2", 3, (1, 0, -3, -1, 0, 1), (2, 3, 6)),
)


class Budget(Exception):
    pass


def poll():
    if time.monotonic() >= DEADLINE:
        raise Budget("wall-time guard")


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def add(table, key, amount):
    value = table.get(key, 0) + amount
    if value:
        if value.bit_length() > MAX_BITS:
            raise Budget("integer-size guard")
        if len(table) >= MAX_VECTOR_TERMS and key not in table:
            raise Budget("vector-size guard")
        table[key] = value
    else:
        table.pop(key, None)


def compose(g, h):
    a, b, c, d, p, q = g
    u, v, r, s, t, z = h
    return (a*u + b*r, a*v + b*s, c*u + d*r, c*v + d*s,
            a*t + b*z + p, c*t + d*z + q)


class Search:
    def __init__(self, name, k, affine, orders):
        self.name = name
        self.orders = orders
        self.generators = (affine, (-1, 0, k, 1, 0, 0),
                           (1, 1, 0, -1, 0, 0))
        self.index = {IDENTITY: 0}
        self.maps = [IDENTITY]
        self.words = [()]
        self.edges = [[UNKNOWN] * 3]
        self.layer = [0]
        self.columns = [{(0, 0): 1}]
        self.cached_terms = 1
        self.full_length = 0
        self.partial_count = 0

    def grow(self):
        # Minimal left-coset representatives form a prefix-closed set of
        # reduced words. BFS stores just one word per alcove, not all words.
        new_layer = []
        for i in self.layer:
            poll()
            for s, h in enumerate(self.generators):
                if self.edges[i][s] != UNKNOWN:
                    continue
                g = compose(self.maps[i], h)
                a, b, c, d, p, q = g
                # (1/7,1/7) is interior in all three fundamental alcoves.
                if min(a + b + 7*p, c + d + 7*q) <= 0:
                    self.edges[i][s] = WALL
                    continue
                j = self.index.get(g)
                if j is None:
                    j = len(self.maps)
                    if j >= MAX_ALCOVES:
                        raise Budget("alcove-count guard")
                    self.index[g] = j
                    self.maps.append(g)
                    self.words.append(self.words[i] + (s,))
                    self.edges.append([UNKNOWN] * 3)
                    self.columns.append(None)
                    new_layer.append(j)
                self.edges[i][s] = j
                self.edges[j][s] = i
        self.layer = new_layer

    def column(self, b):
        s = self.words[b][-1]
        parent = self.edges[b][s]
        out = {}
        # Multiply the parent's canonical vector by the bar-fixed H_s+w.
        # Across a finite chamber wall this product is zero (sign induction).
        for (x, degree), coeff in self.columns[parent].items():
            poll()
            y = self.edges[x][s]
            if y == WALL:
                continue
            require(y >= 0, "missing right neighbor")
            change = len(self.words[y]) - len(self.words[x])
            require(abs(change) == 1, "invalid Coxeter length change")
            add(out, (y, degree), coeff)
            add(out, (x, degree + change), coeff)

        require(out.get((b, 0)) == 1, "incorrect leading term")
        corrections = []
        for (x, degree), coeff in out.items():
            poll()
            require(degree >= 0, "negative degree before constant correction")
            if degree == 0 and x != b:
                require(len(self.words[x]) < len(self.words[b]),
                        "non-lower constant correction")
                corrections.append((x, coeff))

        # Each lower canonical column has constant term only on its diagonal,
        # so all the correction multipliers can be read before subtracting.
        for x, multiplier in corrections:
            poll()
            for key, coeff in self.columns[x].items():
                poll()
                add(out, key, -multiplier * coeff)
        return out


def certify(search, b, column, a, exponent, claimed):
    # Independent certificate check: reconstruct labelled geometric triangles,
    # check Bruhat triangularity, then test bar invariance *by definition*.
    # No search edges, lengths, parent columns or KL correction steps are used.
    k, h1, h2, positive_roots = {
        "A2": (1, 1, 1, 3),
        "B2": (2, 2, 1, 4),
        "G2": (3, 3, 2, 6),
    }[search.name]
    base = ((0, 0), (6 // h1, 0), (0, 6 // h2))
    cx, cy = base[1][0], base[2][1]  # Three times the base centroid

    def dot(x, y, u, v):
        return 2*k*x*u + k*(x*v + y*u) + 2*y*v

    @lru_cache(maxsize=8192)
    def cross(triangle, s):
        # Reflect the opposite vertex in the physical edge using the
        # Weyl-invariant metric. All vertex coordinates are scaled by six.
        ux, uy = triangle[(s + 1) % 3]
        vx, vy = triangle[(s + 2) % 3]
        px, py = triangle[s]
        dx, dy = vx - ux, vy - uy
        zx, zy = px - ux, py - uy
        denom = dot(dx, dy, dx, dy)
        numer = 2 * dot(zx, zy, dx, dy)
        qx, rx = divmod(numer * dx, denom)
        qy, ry = divmod(numer * dy, denom)
        require(rx == ry == 0, "nonintegral scaled reflected vertex")
        vertices = list(triangle)
        vertices[s] = (ux - zx + qx, uy - zy + qy)
        other = tuple(vertices)
        inside = (sum(x for x, y in other) > 0 and
                  sum(y for x, y in other) > 0)
        # A descent crosses a hyperplane separating this alcove from base.
        sides = ((dx*zy - dy*zx) *
                 (dx*(cy - 3*uy) - dy*(cx - 3*ux)))
        require(sides != 0, "ambiguous side of reflecting line")
        return other, sides < 0, inside

    def rebuild(word):
        t = base
        for s in word:
            poll()
            require(s in (0, 1, 2), "invalid generator")
            t, down, inside = cross(t, s)
            require(inside and not down, "word is not reduced and dominant")
        return t

    bw = search.words[b]
    top = rebuild(bw)

    def below_top(t):
        # Greedy subword test (Bruhat lifting property).
        for s in reversed(bw):
            poll()
            if t == base:
                break
            u, down, inside = cross(t, s)
            if down:
                require(inside, "descent left the dominant chamber")
                t = u
        return t == base

    polys = {}
    for (x, degree), coeff in column.items():
        poll()
        polys.setdefault(x, {})[degree] = coeff
    require(polys.get(b) == {0: 1}, "canonical diagonal is not one")

    expected, barred, seen = {}, {}, set()
    for x, poly in polys.items():
        poll()
        word = search.words[x]
        triangle = rebuild(word)
        require(triangle not in seen, "duplicate geometric alcove")
        seen.add(triangle)
        if x != b:
            require(triangle != top and below_top(triangle),
                    "support is not strictly Bruhat-lower")

        # bar(p(w) N_x) = p(w^-1) N_e H_{s1}^-1 ... H_{sr}^-1.
        # Coalesce like terms after each letter; never enumerate subexpressions.
        cur = {}
        for degree, coeff in poly.items():
            poll()
            require(x == b or degree > 0, "lower term not in w Z[w]")
            expected[triangle, degree] = coeff
            cur[base, -degree] = coeff
        for s in word:
            poll()
            nxt = {}
            for (t, degree), coeff in cur.items():
                poll()
                u, down, inside = cross(t, s)
                if not inside:
                    require(not down, "exterior wall is a descent")
                    add(nxt, (t, degree - 1), -coeff)  # Sign: -w^-1
                else:
                    add(nxt, (u, degree), coeff)
                    if not down:  # H_s^-1 = H_s + w - w^-1
                        add(nxt, (t, degree + 1), coeff)
                        add(nxt, (t, degree - 1), -coeff)
            cur = nxt
        for key, coeff in cur.items():
            poll()
            add(barred, key, coeff)

    require(len(barred) == len(expected), "bar changed the support")
    for key, coeff in expected.items():
        poll()
        require(barred.get(key) == coeff, "column is not bar invariant")
    # Triangular normalization and bar invariance uniquely specify the column.
    aw = search.words[a]
    actual = barred.get((rebuild(aw), exponent), 0)
    require(actual == claimed and actual != 0 and exponent > positive_roots,
            "refuting coefficient did not verify")
    return {
        "finite_type": search.name,
        "coxeter_orders_01_02_12": search.orders,
        "finite_sign_generators": [1, 2],
        "A_reduced_word": aw,
        "B_reduced_word": bw,
        "positive_finite_roots": positive_roots,
        "w_exponent": exponent,
        "coefficient": actual,
    }


def main():
    global DEADLINE
    searches = []
    verifying = False

    def result(status, witness, note):
        ranges = []
        for s in searches:  # At most three entries
            text = f"{s.name}: lengths 0..{s.full_length} inclusive"
            if s.partial_count:
                text += (f", then first {s.partial_count} B at length "
                         f"{s.full_length + 1}")
            ranges.append(text)
        checked = ("Complete B columns, testing every dominant A <= B "
                   "(absent coefficients are zero); within each length B is "
                   "ordered by its least reduced word lexicographically, "
                   "0<1<2. " + "; ".join(ranges))
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        searches = [Search(*spec) for spec in TYPES]
        for length in range(1, MAX_LENGTH + 1):
            poll()
            for search in searches:
                poll()
                search.grow()
                for b in search.layer:
                    poll()
                    col = search.column(b)
                    witness = None
                    for (a, degree), coeff in col.items():
                        poll()
                        if degree > search.orders[2]:
                            verifying = True
                            DEADLINE = START + 880
                            witness = certify(search, b, col, a, degree, coeff)
                            break
                    search.partial_count += 1
                    if search.partial_count == len(search.layer):
                        search.full_length = length
                        search.partial_count = 0
                    if witness is not None:
                        return result("counterexample", witness,
                                      "The bar-verified canonical column violates the degree bound.")
                    if search.cached_terms + len(col) > MAX_CACHED_TERMS:
                        raise Budget("column-cache guard")
                    search.columns[b] = col
                    search.cached_terms += len(col)
        return result("none_found", None,
                      "No coefficient in the stated finite range violates the bound.")
    except Budget as exc:
        if verifying:
            return result("error", None,
                          f"The {exc} interrupted independent verification.")
        return result("none_found", None,
                      f"The {exc} stopped the search after the indicated complete columns.")
    except Exception as exc:
        return result("error", None, f"Computation stopped on {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
