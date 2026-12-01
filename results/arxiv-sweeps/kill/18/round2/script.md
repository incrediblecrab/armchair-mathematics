```python
import json
import time
from bisect import bisect_left, bisect_right
from functools import lru_cache
from itertools import product
from math import comb

START = time.monotonic()
SEARCH_END = START + 810
END = START + 890
deadline = END


class TimeUp(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise TimeUp


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


@lru_cache(maxsize=256)
def row(n):
    a = [1]
    for k in range(n):
        tick()
        a.append(a[-1] * (n - k) // (k + 1))
    return tuple(a)


@lru_cache(maxsize=128)
def prefix(n):
    p = [0]
    for v in row(n):
        tick()
        p.append(p[-1] + v)
    return tuple(p)


@lru_cache(maxsize=256)
def envelope(n):
    # Integer upper envelope of all RHS lines, restricted to t >= 2.
    b = row(n - 1)
    lines = {row(n)[n // 2 + 1]: 0}
    partial = 0
    for h in range(1, n):
        tick()
        s = b[h - 1]
        partial += s
        c = (1 << (n - 1)) - partial - s
        if s not in lines or c > lines[s]:
            lines[s] = c

    slopes, intercepts, starts = [], [], []
    for s, c in sorted(lines.items()):
        tick()
        while slopes:
            tick()
            # First integer t with s*t+c >= previous line.
            k = -((c - intercepts[-1]) // (s - slopes[-1]))
            if k > starts[-1]:
                break
            slopes.pop()
            intercepts.pop()
            starts.pop()
        starts.append(k if slopes else 2)
        slopes.append(s)
        intercepts.append(c)
    return slopes, intercepts, starts


def violating_t(n, slope, constant):
    ss, cc, start = envelope(n)
    i = bisect_left(ss, slope)
    if i == len(ss):
        return max(start[-1], (cc[-1] - constant) // (slope - ss[-1]) + 1)
    # The difference increases before the slope crossing and decreases
    # afterwards. Check BOTH integers at the switch, not its real abscissa.
    for t in (start[i], max(2, start[i] - 1)):
        j = bisect_right(start, t) - 1
        if constant + slope * t > cc[j] + ss[j] * t:
            return t
    return None


def swap(d, i, j):
    p = list(range(d))
    p[i], p[j] = p[j], p[i]
    return p


class Core:
    def __init__(self, name, d, generators):
        self.name, self.d = name, d
        limit = 1 << d
        images = [[sum(1 << p[i] for i in range(d) if x >> i & 1)
                   for x in range(limit)] for p in generators]
        self.owner = [-1] * limit
        self.orbits = []
        for x in range(limit):
            tick()
            if self.owner[x] != -1:
                continue
            j = len(self.orbits)
            orbit = [x]
            self.owner[x] = j
            for y in orbit:
                tick()
                for image in images:
                    z = image[y]
                    if self.owner[z] == -1:
                        self.owner[z] = j
                        orbit.append(z)
            self.orbits.append(sorted(orbit))
        self.I = range(len(self.orbits))
        self.weight = [len(o) for o in self.orbits]
        self.rank = [o[0].bit_count() for o in self.orbits]
        self.comp = [self.owner[(limit - 1) ^ o[0]] for o in self.orbits]
        # Inclusion between orbits means existence of nested representatives.
        # Transitivity on each orbit lets either representative be fixed.
        self.up = [tuple(j for j in self.I if any(
            x & y == x for y in self.orbits[j])) for x in
            (o[0] for o in self.orbits)]
        self.down = [tuple(j for j in self.I if i in self.up[j]) for i in self.I]
        self.satellites = [-1] + [i for i in self.I if i != self.comp[i]]

        cuts = {0}
        for u in self.up:
            tick()
            principal = sum(1 << j for j in u)
            cuts |= {v | principal for v in cuts}
        self.cuts = sorted(cuts)


def make_cores():
    # Fano points are the nonzero binary triples, numbered 1,...,7.
    # These coordinate permutations and a transvection act on points,
    # distinguishing collinear triples from noncollinear triples.
    fano = [[f(v) - 1 for v in range(1, 8)] for f in (
        lambda v: ((v << 1) & 7) | (v >> 2),
        lambda v: (v & 4) | ((v & 1) << 1) | ((v & 2) >> 1),
        lambda v: v ^ ((v & 1) << 1))]
    return (Core("two named points", 2, []),
            Core("three named points", 3, []),
            Core("two triples", 6, [swap(6, i, i + 1) for i in (0, 1, 3, 4)]),
            Core("Fano plane", 7, fano))


def normalize(c, m, ranks):
    # Truncate a translated surface. For an active complementary pair
    # keep the lower-numbered orbit; discard a self-complementary cell.
    r = [k if 0 <= k <= m else -1 for k in ranks]
    for i, j in enumerate(c.comp):
        if i >= j and r[i] >= 0 and r[j] >= 0 and r[i] + r[j] == m:
            r[i] = -1
    return tuple(r)


def templates(c):
    full = (1 << len(c.I)) - 1
    seen = set()
    for cut in c.cuts:
        tick()
        frontier = sum(1 << i for i in c.I if cut >> i & 1 and
                       not any(j != i and cut >> j & 1 for j in c.down[i]))
        outside = full ^ cut
        rim = sum(1 << i for i in c.I if outside >> i & 1 and
                  not any(j != i and outside >> j & 1 for j in c.up[i]))
        for support, jump in ((cut, 0), (outside, 0), (frontier, 0),
                              (frontier | rim, 1), (full, 1), (full, 3)):
            if not support:
                continue
            # A common height minus these depths strictly decreases along
            # strict core inclusions, even across a jump into the upset.
            v = tuple(c.rank[i] + jump * ((cut >> i) & 1)
                      if support >> i & 1 else None for i in c.I)
            if v not in seen:
                seen.add(v)
                yield v


def structured(cores, coarse):
    sizes = ((8, 128, 1024, 32, 512, 16, 64, 256) if coarse else
             (*range(1, 41), 48, 63, 64, 95, 96, 127, 128, 191, 192,
              255, 256, 383, 384, 511, 512, 767, 768, 1023, 1024))
    for m in sizes:
        for c in cores:
            tick()
            n = c.d + m
            top = n + 3
            if coarse:
                heights = sorted({1, c.d, n // 3, 2 * n // 5, n // 2,
                                  n // 2 + 1, 2 * n // 3, m})
            elif m <= 128:
                heights = range(top + 1)
            else:
                # The h-lines on the RHS exchange rank maximizers close
                # to (t-2)n/(2t-3); search both orientations nearby.
                centers = {0, c.d, n // 2, m}
                for t in (3, 4, 5, 6, 8, 12, 16, 24, 32):
                    a = (t - 2) * n // (2 * t - 3)
                    centers.update((a, n - a))
                heights = sorted({a + delta for a in centers
                                  for delta in range(-2, 4)
                                  if 0 <= a + delta <= top})
            seen = set()
            for v in templates(c):
                for h in heights:
                    tick()
                    r = normalize(c, m, (-1 if a is None else h - a for a in v))
                    if max(r) >= 0 and r not in seen:
                        seen.add(r)
                        yield c, m, r


def exhaustive(c):
    # All antichains invariant under permutations of the tail: each of
    # the four named-point sections is absent or has one tail rank.
    for m in range(1, 33):
        for r in product(range(-1, m + 1), repeat=len(c.I)):
            tick()
            if max(r) < 0:
                continue
            if any(r[i] >= 0 and r[j] >= 0 and r[i] + r[j] == m
                   for i, j in enumerate(c.comp)):
                continue
            if any(i != j and 0 <= r[i] <= r[j]
                   for i in c.I for j in c.up[i]):
                continue
            yield c, m, r


class Profile:
    def __init__(self, c, m, r):
        self.c, self.m, self.r = c, m, r
        self.b, self.p = row(m), prefix(m)
        self.slope = sum(c.weight[i] * self.b[r[i]] for i in c.I if r[i] >= 0)
        # E consists of sets incomparable (including inequality) with R,
        # excluding complements of R. Each fiber is an interval minus a hole.
        self.lo = [1 + max(r[j] for j in c.up[i]) for i in c.I]
        self.hi = [min((r[j] for j in c.down[i] if r[j] >= 0),
                       default=m + 1) - 1 for i in c.I]
        self.hole = [m - r[j] if r[j] >= 0 else -1 for j in c.comp]

    def mass(self, lo, hi, hole):
        if lo > hi:
            return 0
        v = self.p[hi + 1] - self.p[lo]
        return v - self.b[hole] if lo <= hole <= hi else v

    def constant(self, s):
        c, m = self.c, self.m
        lo, hi = self.lo.copy(), self.hi.copy()
        satellite = 0
        if s >= 0:
            # A2 takes an entire eligible core orbit section. Its core
            # orbit is not its own complement, so it is uncomplemented.
            hole = self.hole[s]
            satellite = c.weight[s] * self.mass(lo[s], hi[s], hole)
            if satellite:
                first = lo[s] + (lo[s] == hole)
                last = hi[s] - (hi[s] == hole)
                for i in c.down[s]:
                    lo[i] = max(lo[i], last + 1)
                for i in c.up[s]:
                    hi[i] = min(hi[i], first - 1)

        # Of the remaining B, A1 takes one representative of every
        # complementary pair meeting B: |B| - |B intersect comp(B)|/2.
        size = overlap = 0
        for i, j in enumerate(c.comp):
            size += c.weight[i] * self.mass(lo[i], hi[i], self.hole[i])
            a, b = max(lo[i], m - hi[j]), min(hi[i], m - lo[j])
            v = self.mass(a, b, self.hole[i])
            other = m - self.hole[j]
            if a <= other <= b and other != self.hole[i]:
                v -= self.b[other]
            overlap += c.weight[i] * v
        require(overlap % 2 == 0, "odd number of paired background sets")
        return satellite + size - overlap // 2


def stated_rhs(n, t):
    require(n >= 2 and t >= 2, "outside conjecture domain")
    best = t * comb(n, n // 2 + 1)
    z = 0
    for h in range(1, n):
        tick()
        v = comb(n - 1, h - 1)
        z += v
        best = max(best, (1 << (n - 1)) - z + (t - 1) * v)
    return best


def literal(c, m, r, s, t):
    # Definition-level checker on actual subsets, not orbit counts.
    n = c.d + m
    mask = (1 << n) - 1
    coremask = (1 << c.d) - 1
    universe = range(mask + 1)
    R = {x for x in universe
         if r[c.owner[x & coremask]] == (x >> c.d).bit_count()}

    def outside(x, family):
        return all((x & y) not in (x, y) for y in family)

    E = set()
    for x in universe:
        tick()
        if (mask ^ x) not in R and outside(x, R):
            E.add(x)
    S = {x for x in E if c.owner[x & coremask] == s}
    B = set()
    for x in E:
        tick()
        if outside(x, S):
            B.add(x)
    A = R | {x for x in B if (mask ^ x) not in B or x < (mask ^ x)}
    D = R | S
    families = [A, D] + [R] * min(2, t - 2)
    for i, F in enumerate(families):
        for x in F:
            tick()
            require((mask ^ x) not in F, "literal complementary pair")
            for G in families[i + 1:]:
                require(all(x == y or (x & y) not in (x, y) for y in G),
                        "literal proper cross-inclusion")
    return len(A) + len(D) + (t - 2) * len(R)


def independent(c, m, r, s, t):
    # Split off the highest numbered tail point, making the A1 tie-break
    # constant on each type. Keep EVERY actual core mask, not its orbit.
    # A row bit k represents all k-subsets of the remaining m-1 points.
    d = c.d + 1
    N = 1 << d
    high = N >> 1
    bits = (1 << m) - 1

    def complement(F):
        return [int(format(v, "0%db" % m)[::-1], 2) for v in reversed(F)]

    def proper_up(F):
        # Inclusive upset, then traverse one more lattice cover.
        U = [bits ^ ((v & -v) - 1) if v else 0 for v in F]
        for j in range(d):
            tick()
            b = 1 << j
            for x in range(N):
                if x & b:
                    U[x] |= U[x ^ b]
        P = [(v << 1) & bits for v in U]
        for x in range(N):
            tick()
            y = x
            while y:
                b = y & -y
                P[x] |= U[x ^ b]
                y ^= b
        return P

    def shadow(F):
        return [x | y | z for x, y, z in
                zip(F, proper_up(F), complement(proper_up(complement(F))))]

    R = []
    for x in range(N):
        tick()
        k = r[c.owner[x & (high - 1)]] - int(bool(x & high))
        R.append(1 << k if 0 <= k < m else 0)
    E = [bits & ~(a | b) for a, b in zip(shadow(R), complement(R))]
    S = [v if c.owner[x & (high - 1)] == s else 0 for x, v in enumerate(E)]
    B = [v & ~u for v, u in zip(E, shadow(S))]
    A = [R[x] | (v & ~w if x & high else v)
         for x, (v, w) in enumerate(zip(B, complement(B)))]
    D = [u | v for u, v in zip(R, S)]
    families = [A, D] + [R] * min(2, t - 2)
    for i, F in enumerate(families):
        require(not any(a & b for a, b in zip(F, complement(F))),
                "complementary pair in independent checker")
        U = proper_up(F)
        for j, G in enumerate(families):
            if i != j:
                require(not any(a & b for a, b in zip(U, G)),
                        "proper cross-inclusion in independent checker")

    weights = row(m - 1)

    def count(F):
        total = 0
        for v in F:
            tick()
            while v:
                tick()
                b = v & -v
                total += weights[b.bit_length() - 1]
                v ^= b
        return total

    return count(A) + count(D) + (t - 2) * count(R)


def verify(c, m, r, s, t, predicted):
    # The same rank profile up to vertical translation, on the two
    # smallest positive tails. Test two adjacent translations as well.
    base = min(k for k in r if k >= 0)
    for small in (1, 2):
        for shift in (base, base - 1):
            rr = normalize(c, small, (k - shift if k >= 0 else -1 for k in r))
            p = Profile(c, small, rr)
            exact = literal(c, small, rr, s, t)
            require(exact == t * p.slope + p.constant(s),
                    "direct small-member count disagrees")
            require(exact == independent(c, small, rr, s, t),
                    "small-member checkers disagree")
    actual = independent(c, m, r, s, t)
    if c.d + m <= 10:
        require(actual == literal(c, m, r, s, t), "literal witness mismatch")
    rhs = stated_rhs(c.d + m, t)
    require(actual == predicted and actual > rhs, "witness does not refute bound")
    return {
        "n": c.d + m, "t": t, "core_size": c.d, "tail_size": m,
        "core_orbits_as_bitmasks": c.orbits, "tail_rank_by_orbit": r,
        "satellite_orbit": s, "sum": actual, "rhs": rhs,
        "construction": (
            "Element j has bit j-1; the core occupies the low bits. "
            "R takes the indicated tail rank in each core orbit (-1 means absent). "
            "E consists of sets neither comparable by inclusive inclusion to any "
            "member of R nor complementary to any member of R. "
            "S takes all E in the satellite orbit (-1 means empty). "
            "B takes all E incomparable by inclusive inclusion to every member of S. "
            "A1 is R plus each X in B whose complement is outside B or has a larger "
            "integer mask than X; A2 is R union S; all further families are R."
        )
    }


def main():
    global deadline
    coverage = []
    status, witness = "none_found", None
    note = "No violation was found in the covered constructions; this is not a proof."
    try:
        two, three, blocks, fano = make_cores()
        models = (three, fano, blocks)
        stages = (
            ("coarse upset/frontier/jump surfaces", structured(models, True), 250),
            ("all complement-free two-named-point profiles", exhaustive(two), 210),
            ("dense upset/frontier/jump surfaces", structured(models, False), 810),
        )
        for name, stream, seconds in stages:
            deadline = min(SEARCH_END, time.monotonic() + seconds)
            report = {"stage": name, "evaluations": 0, "last": None,
                      "stream": "prefix"}
            coverage.append(report)
            hit = None
            try:
                for c, m, r in stream:
                    tick()
                    p = Profile(c, m, r)
                    for s in c.satellites:
                        tick()
                        a = p.constant(s)
                        t = violating_t(c.d + m, p.slope, a)
                        report["evaluations"] += 1
                        report["last"] = (c.name, m, r, s)
                        if t is not None:
                            hit = (c, m, r, s, t, a + t * p.slope)
                            break
                    if hit is not None:
                        break
                else:
                    report["stream"] = "complete"
            except TimeUp:
                pass
            if hit is not None:
                deadline = END
                witness = verify(*hit)
                status = "counterexample"
                note = "Independent reconstruction verifies every hypothesis and a strict excess over the stated maximum."
                break
            if time.monotonic() >= SEARCH_END:
                break
    except Exception as exc:
        status, witness = "error", None
        note = ("Verification or search failed: " + type(exc).__name__ +
                (": " + str(exc) if str(exc) else "") + ".")

    checked = (
        "All integer t>=2 per evaluation; one evaluation is one shared rank profile "
        "and one satellite choice (empty first, then each non-self-complementary "
        "core orbit in increasing index). Exact deterministic stream prefixes, "
        "with last=(core,tail size,rank vector,satellite): " +
        json.dumps(coverage, separators=(",", ":"))
    )
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
