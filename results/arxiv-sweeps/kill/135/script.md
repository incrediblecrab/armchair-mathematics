```python
import json
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, gcd
from time import monotonic

START = monotonic()
END = START + 875  # Leave time for unwinding and producing the report.
cutoff = END
MAX_N = 7


class Expired(Exception):
    pass


class SliceExpired(Exception):
    pass


def tick():
    t = monotonic()
    if t >= END:
        raise Expired
    if t >= cutoff:
        raise SliceExpired


def timed(seconds, fn, *args):
    global cutoff
    old = cutoff
    cutoff = min(END, monotonic() + seconds)
    try:
        return fn(*args)
    except SliceExpired:
        return None  # Unknown, never an infeasibility decision.
    finally:
        cutoff = old


def partitions(s, cap):
    tick()
    if not s:
        yield ()
    else:
        for i in range(min(s, cap), 0, -1):
            tick()
            for tail in partitions(s - i, i):
                yield (i,) + tail


def padded(p, n):
    return p + (0,) * (n - len(p))


def evaluate(p, x):
    v = 0
    for a in reversed(p):
        v = x * v + a
    return v


def heights(n, after=None):
    # Lexicographic successors, without a path catalogue.
    h = list(range(1, n + 1) if after is None else after)
    if after is None:
        yield tuple(h)
    while True:
        tick()
        i = n - 2
        while i >= 0 and h[i] == n:
            i -= 1
        if i < 0:
            return
        h[i] += 1
        for j in range(i + 1, n):
            h[j] = max(j + 1, h[j - 1])
        yield tuple(h)


def pivot(v):
    return next((i for i, x in enumerate(v) if x), len(v))


def support_bound(d, maximum):
    # In a minimum-support solution, all subset sums of its distinct columns
    # differ: an equal pair lets us subtract an integer relation until one
    # multiplicity vanishes, introducing no new column. Each coordinate of
    # a sum of s columns is in [0,s*maximum].
    s = 1
    while (1 << s) <= (1 + s * maximum) ** d:
        tick()
        s += 1
    return s - 1


class Model:
    def __init__(self, n):
        self.n = n
        self.shapes = list(partitions(n, n))
        self.rows = [padded(p, n) for p in self.shapes]
        self.d = len(self.rows)
        self.index = {p: i for i, p in enumerate(self.shapes)}
        self.sq = [sum(x*x for x in p) for p in self.rows]
        self.wt = [sum((n-1-i)*x for i, x in enumerate(p)) for p in self.rows]
        self.parents = []
        self.label = []
        for p, row in zip(self.shapes, self.rows):
            tick()
            f = 1
            for x in set(p):
                f *= factorial(p.count(x))
            self.label.append(f)
            incoming = {}
            for i in range(n):
                for j in range(i+1, n):
                    for h in range(1, row[j]+1):
                        tick()
                        a = list(row)
                        a[i] += h
                        a[j] -= h
                        weight = a[i] - a[j]
                        parent = tuple(sorted(filter(None, a), reverse=True))
                        k = self.index[parent]
                        incoming[k] = incoming.get(k, 0) + weight
            self.parents.append(incoming)

        # A disjoint union of cliques of sizes conjugate to p has
        # lexicographically leading monomial shape p: its chi is
        # (product of clique-size factorials) times the product of e_size.
        self.cliques = []
        for i, p in enumerate(self.shapes):
            tick()
            h = []
            for j in range(1, p[0]+1):
                size = sum(x >= j for x in p)
                h.extend([len(h)+size] * size)
            col = self.column(tuple(h))
            if pivot(col) != i:
                raise ArithmeticError("incorrect clique pivot")
            self.cliques.append(col)
        self.guides = None
        self.bound = support_bound(self.d, factorial(n))

    def polynomial(self, mi):
        # Put t=(1+u)^(-alpha), E_i=x_i*d/dx_i. Orders 0 and 1 of
        # D-eigenvalue vanish on the whole homogeneous degree-n space.
        # At order 2, after cancelling scalars and multiplying by 2, the
        # operator is sum E_i^2 - 2*alpha*sum_{i<j}
        # (x_i E_i-x_j E_j)/(x_i-x_j). Its diagonal is sq-2*alpha*wt.
        # Pairing swapped monomials with exponents a>b gives weight a-b
        # on each strictly interior transfer, as counted in parents.
        #
        # We use the usual dominance triangularity of the Macdonald
        # operator in monomial symmetrics. On strict descendants of mu the
        # order-2 diagonal gaps are generically nonzero (already at alpha=0).
        # Thus triangular back substitution for the MONIC eigenvector is
        # regular at u=0: divide the eigen-equations by u^2 first. The given
        # normalization vanishes to order n, so the vector computed here is
        # exactly [u^n]J, not the value of a monic specialization at a pole.
        n = self.n
        mu = self.shapes[mi]
        top = [1]
        for i, width in enumerate(mu):
            for j in range(1, width+1):
                tick()
                arm = width-j
                leg1 = 1 + sum(b >= j for b in mu[i+1:])
                a = [0] * (len(top)+1)
                for k, v in enumerate(top):
                    a[k] -= arm*v
                    a[k+1] += leg1*v
                top = a

        P = [(0,) * (n+1) for _ in self.rows]
        P[mi] = tuple(top)
        for i in range(mi+1, self.d):
            tick()
            s = [0] * (n+1)
            for k, w in self.parents[i].items():
                for j, a in enumerate(P[k]):
                    s[j] -= 2*w*a
            if not any(s):
                continue
            d0 = self.sq[mi] - self.sq[i]
            d1 = -2*(self.wt[mi] - self.wt[i])
            if d0 <= 0:
                raise ArithmeticError("invalid dominance gap")
            coeff = []
            prev = 0
            for j in range(n+1):
                prev = Fraction((s[j-1] if j else 0) - d1*prev, d0)
                coeff.append(prev)
            # Check polynomial division including the highest coefficient;
            # never truncate a rational function and assume it is polynomial.
            if d1*prev != s[n]:
                raise ArithmeticError("inexact polynomial division")
            P[i] = tuple(coeff)
        return P

    @lru_cache(maxsize=24)
    def column(self, h):
        # Stream unlabeled proper color classes. To obtain the coefficient
        # of ONE fixed monomial, only classes of equal size may swap labels.
        n = self.n
        v = [0] * self.d
        last, sizes = [], []

        def visit(j):
            tick()
            if j == n:
                i = self.index[tuple(sorted(sizes, reverse=True))]
                v[i] += self.label[i]
                return
            for k, old in enumerate(last):
                if h[old] <= j:  # heights are nondecreasing; indices here are 0-based
                    last[k] = j
                    sizes[k] += 1
                    visit(j+1)
                    sizes[k] -= 1
                    last[k] = old
            last.append(j)
            sizes.append(1)
            visit(j+1)
            sizes.pop()
            last.pop()

        visit(0)
        if v[-1] != factorial(n):
            raise ArithmeticError("incorrect squarefree coefficient")
        return tuple(v)

    def clique_solution(self, v):
        a = list(v)
        for i, c in enumerate(self.cliques):
            tick()
            if not a[i]:
                continue
            q, rem = divmod(a[i], c[i])
            if q < 0 or rem:
                return False
            for j in range(i, self.d):
                a[j] -= q*c[j]
        return not any(a)

    def make_guides(self):
        # A bounded shortlist is used ONLY to prove feasibility.
        g = [[] for _ in self.rows]
        for h in heights(self.n):
            tick()
            v = self.column(h)
            i = pivot(v)
            c = self.cliques[i]
            if v == c:
                continue
            key = (gcd(v[i], c[i]),
                   sum(abs(c[i]*x - v[i]*y) for x, y in zip(v, c)), v)
            if key not in g[i]:
                g[i].append(key)
                g[i].sort()
                del g[i][8:]
        self.guides = [[item[2] for item in row] for row in g]

    def guided(self, a):
        tick()
        if self.clique_solution(a):
            return True
        i = pivot(a)
        c = self.cliques[i]
        b, m = a[i], c[i]
        if b % m == 0:
            z = tuple(x-(b//m)*y for x, y in zip(a, c))
            if min(z) >= 0 and self.guided(z):
                return True

        # Fill a pivot with copies of c and one other column. Intersect
        # the exact congruence for their counts with all coordinate bounds.
        for v in self.guides[i]:
            tick()
            w = v[i]
            g = gcd(w, m)
            if b % g:
                continue
            mod = m//g
            residue = (b//g * pow(w//g, -1, mod)) % mod if mod > 1 else 0
            lo, hi = 1, b//w
            for x, y, z in zip(a, c, v):
                slope, rhs = m*z - w*y, m*x - b*y
                if slope > 0:
                    hi = min(hi, rhs//slope)
                elif slope < 0:
                    lo = max(lo, -((-rhs)//slope))
                elif rhs < 0:
                    hi = -1
                    break
            first = lo + (residue-lo) % mod
            last = hi - (hi-residue) % mod
            if first > last:
                continue
            for t in (first,) if first == last else (first, last):
                q = (b-t*w)//m
                z = tuple(x-q*y-t*s for x, y, s in zip(a, c, v))
                if self.guided(z):
                    return True
        return False

    def exhaustive(self, a, slots, after=None):
        tick()
        if self.clique_solution(a):
            return True
        if not slots:
            return False
        i = pivot(a)
        # In any representation some column has the first nonzero pivot
        # of a, and no column has an earlier one. Within a pivot select
        # distinct paths in increasing order, taking their full counts.
        for h in heights(self.n, after):
            tick()
            v = self.column(h)
            if pivot(v) != i:
                continue
            upper = min(x//y for x, y in zip(a, v) if y)
            for t in range(upper, 0, -1):
                tick()
                z = tuple(x-t*y for x, y in zip(a, v))
                if self.exhaustive(z, slots-1, h if z[i] else None):
                    return True
        return False


def binomial_rows(P, n):
    a = [tuple(evaluate(p, j) for p in P) for j in range(n+1)]
    out = []
    while a:
        tick()
        out.append(a[0])
        a = [tuple(y-x for x, y in zip(v, w)) for v, w in zip(a, a[1:])]
    return out


# Independent verification: no transfer matrix, clique decomposition, or
# restricted-growth color-class enumeration from the search is used here.
def permutations_once(values):
    a = sorted(values)
    while True:
        tick()
        yield a
        i = len(a)-2
        while i >= 0 and a[i] >= a[i+1]:
            i -= 1
        if i < 0:
            return
        j = len(a)-1
        while a[j] <= a[i]:
            j -= 1
        a[i], a[j] = a[j], a[i]
        a[i+1:] = reversed(a[i+1:])


def b2(x):
    return x*(x-1)//2


def verify_target(model, mi, P, r, B):
    n = model.n
    mu = model.rows[mi]
    active = [(p, f) for p, f in zip(model.rows, P) if any(f)]
    for p, f in active:
        if len(f) > n+1 or any(sum(p[:i]) > sum(mu[:i]) for i in range(1, n+1)):
            raise ArithmeticError("verification found invalid degree or support")

    ks = range(1, n+4)
    coeff = {}
    for k in ks:
        tick()
        normal = 1
        for i in range(n):
            for j in range(1, mu[i]+1):
                normal *= -(mu[i]-j + k*(1+sum(mu[b] >= j for b in range(i+1, n))))
        if evaluate(P[mi], -k) != normal:
            raise ArithmeticError("integral-form normalization failed verification")
        coeff[k] = [evaluate(f, -k) for _, f in active]

    # Evaluate [u^2](D-Lambda)P(-k) directly at distinct integer x,
    # q=1+u, t=(1+u)^k. On each monomial the shift is (1+u)^a_i.
    # This residual is polynomial of degree <= n+2 in k. Together with
    # normalization and dominance, its vanishing identifies the generic
    # limit uniquely, regardless of degeneracies at particular alpha.
    #
    # The nodes below separate symmetric polynomials of degree <= n:
    # multiply by the Vandermonde. The resulting alternating polynomial
    # vanishes also at repeated coordinates and hence, by sorting, on the
    # entire nonnegative integer simplex of sum <= n+n*(n-1)/2. A
    # polynomial of at most that degree vanishing there is zero (Newton
    # binomial basis). The operator residual is symmetric polynomial:
    # its apparent simple diagonal poles cancel in swapped pairs.
    for total in range(n+1):
        for part in partitions(total, total):
            tick()
            shift = padded(part, n)
            x = [shift[i]+n-1-i for i in range(n)]
            L, pairs = [], 0
            for i in range(n):
                lin = 0
                for j in range(n):
                    if i != j:
                        v = Fraction(x[i], x[i]-x[j])
                        pairs += lin*v
                        lin += v
                L.append(lin)
            powers = [[xi**a for a in range(n+1)] for xi in x]
            data = []
            for p, _ in active:
                tick()
                value, deriv = 0, [0]*n
                for a in permutations_once(p):
                    tick()
                    w = 1
                    for i in range(n):
                        w *= powers[i][a[i]]
                    value += w
                    for i in range(n):
                        deriv[i] += w*a[i]
                data.append((value, value*sum(map(b2, p)),
                             sum(t*d for t, d in zip(L, deriv))))
            for k in ks:
                tick()
                scalar = (b2(k)*sum(L) + k*k*pairs
                          - sum(b2(mu[i]+k*(n-1-i)) for i in range(n)))
                if sum(c*(scalar*v+s+k*d)
                       for c, (v, s, d) in zip(coeff[k], data)):
                    raise ArithmeticError("defining difference operator failed verification")

    other = tuple(sum((-1)**(r-j)*comb(r, j)*evaluate(f, j)
                      for j in range(r+1)) for f in P)
    if B != other:
        raise ArithmeticError("binomial coefficient failed verification")


def word_paths(n, north=0, east=()):
    tick()
    if len(east) == n:
        yield east
    else:
        if north < n:
            yield from word_paths(n, north+1, east)
        if len(east) < north:
            yield from word_paths(n, north, east+(north,))


def direct_possible(model, r, target):
    n = model.n
    K = sum((-1)**(r-j)*comb(r, j)*j**n for j in range(r+1))
    if r == 0:
        return not any(target)
    if any(x != int(x) or x < 0 for x in target):
        return False
    if target[-1] != K*factorial(n):
        return False

    @lru_cache(maxsize=16)
    def colors(h):
        edges = [(i, j) for i in range(n) for j in range(i+1, h[i])]
        out = []
        for p in model.shapes:
            tick()
            labels = [i for i, s in enumerate(p) for _ in range(s)]
            count = 0
            for coloring in permutations_once(labels):
                tick()
                if all(coloring[i] != coloring[j] for i, j in edges):
                    count += 1
            out.append(count)
        return tuple(out)

    # Direct multiset enumeration in decreasing path order, with an
    # explicit ordered-partition count. Bounds here need only the elementary
    # subset-sum lemma, not any structural property of interval graphs.
    def enumerate_counts(a, remaining, before, slots):
        tick()
        if remaining == 0:
            return not any(a)
        if slots == 0:
            return False
        for h in word_paths(n):
            tick()
            if before is not None and h >= before:
                continue
            v = colors(h)
            top = min([remaining] + [x//y for x, y in zip(a, v) if y])
            for t in range(top, 0, -1):
                tick()
                z = tuple(x-t*y for x, y in zip(a, v))
                if enumerate_counts(z, remaining-t, h, slots-1):
                    return True
        return False

    try:
        return enumerate_counts(tuple(map(int, target)), K, None,
                                support_bound(len(target), factorial(n)))
    finally:
        colors.cache_clear()


completed = {}
verifying = False


def record(model, mi, r):
    completed.setdefault((model.n, model.shapes[mi]), set()).add(r)


def describe():
    # Report formatting is bounded by the 44 partitions of sizes 1..7.
    groups = []
    for n in range(1, MAX_N+1):
        rows = [(p, rs) for (nn, p), rs in completed.items() if nn == n]
        if not rows:
            continue
        # p(n) for n=1,...,7; used solely to abbreviate the report.
        if (len(rows) == (1, 2, 3, 5, 7, 11, 15)[n-1]
                and all(len(rs) == n+1 for _, rs in rows)):
            groups.append(f"n={n}: all partitions, r=0..{n}")
        else:
            detail = ", ".join(f"{p}:{{{','.join(map(str, sorted(rs)))}}}"
                               for p, rs in sorted(rows, reverse=True))
            groups.append(f"n={n} (mu:r): {detail}")
    return ("Completed coefficient decisions (r=0 tests the constant term): "
            + ("; ".join(groups) if groups else "empty range"))


def confirm(model, mi, P, r, B):
    global verifying
    verifying = True
    verify_target(model, mi, P, r, B)
    if direct_possible(model, r, B):
        raise ArithmeticError("independent assignment search disagrees")
    record(model, mi, r)
    return {
        "n": model.n, "mu": model.shapes[mi], "r": r,
        "monomial_shapes": model.shapes,
        "binomial_coefficient_vector": [str(x) for x in B],
    }


def search():
    pending = []
    for n in range(1, MAX_N+1):
        tick()
        m = Model(n)
        # Strict reading: nonempty ORDERED blocks; repeated paths allowed,
        # with no r! divisibility condition. Inserting a new element either
        # into a block or as a singleton gives K(s,r)=r*(K(s-1,r)+K(s-1,r-1)).
        K = [1]+[0]*n
        for s in range(1, n+1):
            K = [0]+[r*(K[r]+K[r-1]) for r in range(1, n+1)]
        polys = []
        targets = []
        for mi in range(m.d):
            tick()
            P = m.polynomial(mi)
            rows = binomial_rows(P, n)
            if any(rows[0]):
                return confirm(m, mi, P, 0, rows[0])
            record(m, mi, 0)
            polys.append(P)
            targets.append(rows)

        # Increasing n, then cheaper (smaller assignment count) first.
        # Try cheap positive certificates throughout the requested range
        # before letting a difficult exhaustive search consume the budget.
        for r in sorted(range(1, n+1), key=lambda r: (K[r], r)):
            for mi in range(m.d):
                tick()
                B = targets[mi][r]
                if (any(x < 0 or x != int(x) for x in B)
                        or B[-1] != K[r]*factorial(n)):
                    return confirm(m, mi, polys[mi], r, B)
                # Every path has squarefree coefficient n!, so matching
                # this vector enforces exactly K[r] paths, not just a cone
                # equality with an unspecified number of summands.
                v = tuple(map(int, B))
                if m.clique_solution(v):
                    record(m, mi, r)
                    continue
                if m.guides is None:
                    m.make_guides()
                if timed(0.15, m.guided, v):
                    record(m, mi, r)
                else:
                    pending.append((m, mi, polys[mi], r, v))

    seconds = 0.25
    while pending:
        tick()
        unknown = []
        for m, mi, P, r, v in pending:
            tick()
            result = timed(seconds, m.exhaustive, v, m.bound)
            if result is None:
                unknown.append((m, mi, P, r, v))
            elif result:
                record(m, mi, r)
            else:
                return confirm(m, mi, P, r, v)
        pending = unknown
        seconds = min(875, seconds*4)
    return None


def main():
    status, witness = "none_found", None
    try:
        witness = search()
        if witness is None:
            note = "Every coefficient in the specified finite range admits the required assignment."
        else:
            status = "counterexample"
            note = "The defining eigenproblem and a separate direct coloring search certify the refuting coefficient."
    except Expired:
        if verifying:
            note = "The time budget expired during independent verification, so no counterexample is reported."
        else:
            note = "Only completed coefficient decisions are listed because the time budget expired."
    except Exception as exc:
        status = "error"
        note = f"The search stopped with {type(exc).__name__}: {exc}."
    print(json.dumps({"status": status, "checked": describe(),
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
