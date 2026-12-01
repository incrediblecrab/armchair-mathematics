```python
from time import monotonic

DEADLINE = monotonic() + 875

import json
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, count


class Deadline(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise Deadline


def timed(iterable):
    for x in iterable:
        tick()
        yield x


def bits(mask):
    while mask:
        tick()
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def pairs(k):
    return k * (k - 1) // 2


def pair_cost(rows, total):
    # Minimum sum of binomial(row size, 2) for this total.
    q, r = divmod(total, rows)
    return rows * pairs(q) + r * q


def cells(rows, n):
    return tuple(i * n + j for i, row in enumerate(rows) for j in bits(row))


def single_sets(m, n, size):
    # Choose the lexicographically least tuple of row masks in an orbit,
    # ordering rows by decreasing size first. In such a tuple the selected
    # bits in each still-indistinguishable column class form a low-bit prefix.
    # These necessary conditions need not give a unique orbit representative.
    def visit(rows, left, budget, last_size, classes):
        tick()
        h = m - len(rows)
        if h == 0:
            if left == 0:
                yield cells(rows, n)
            return
        if left > h * last_size or pair_cost(h, left) > budget:
            return
        for k in timed(range(min(last_size, left), (left + h - 1) // h - 1, -1)):
            if pairs(k) > budget:
                continue
            for cols in timed(combinations(range(n), k)):
                v = sum(1 << j for j in cols)
                if rows and k == last_size and v < rows[-1]:
                    continue
                if any((v & w).bit_count() > 1 for w in rows):
                    continue
                new = []
                for block in classes:
                    a, b = block & v, block & ~v
                    if a and b and a >= (b & -b):
                        break
                    if a:
                        new.append(a)
                    if b:
                        new.append(b)
                else:
                    yield from visit(rows + (v,), left - k, budget - pairs(k),
                                     k, new)

    yield from visit((), size, pairs(n), n, [(1 << n) - 1])


def monomial(a, b, n):
    i, j = divmod(a, n)
    k, l = divmod(b, n)
    return min(i, k), max(i, k), min(j, l), max(j, l)


class Grid:
    def __init__(self, m, n):
        if min(m, n) < 3:
            raise ValueError("outside the conjectured domain")
        self.m, self.n, self.N = m, n, m * n
        self.all = (1 << self.N) - 1
        # Each off-diagonal coefficient fixes one entry, or the sum of
        # the two opposite-corner entries. Diagonals are fixed separately.
        groups = {}
        for a, b in timed(combinations(range(self.N), 2)):
            groups.setdefault(monomial(a, b, n), []).append((a, b))
        self.groups = tuple(groups.values())

    def labels(self, S, M, merged):
        lab = [-1] * self.N
        for a in S:
            lab[a] = a
        for a, b in M:
            lab[a], lab[b] = a, a if (a, b) in merged else b
        return lab

    def var(self, i, j):
        if i < 0 or j < 0 or i == j:
            return 0
        return 1 + max(i, j) * self.N + min(i, j)

    def directions(self, lab, loose):
        # Work with perturbations from the displayed Gram matrix, not its
        # entries. After equality contractions every equation is v=0 or
        # v+w=0. A variable of a loose matched pair can only decrease:
        # its base value is 1 and both endpoint vectors are unit vectors.
        graph, pinned = {}, set()
        tight = {self.var(a, b): (a, b) for a, b in loose}
        for group in timed(self.groups):
            a, b = group[0]
            v = self.var(lab[a], lab[b])
            w = 0
            if len(group) == 2:
                a, b = group[1]
                w = self.var(lab[a], lab[b])
            if v and w:
                graph.setdefault(v, []).append(w)
                graph.setdefault(w, []).append(v)
            elif v or w:
                pinned.add(v or w)
                graph.setdefault(v or w, [])
        signs, forced, free = {}, set(), False
        for root in timed(graph):
            if root in signs:
                continue
            stack, marks, hits = [root], set(), []
            signs[root] = 1
            fixed = False
            while stack:
                tick()
                v = stack.pop()
                fixed |= v in pinned
                if v in tight:
                    marks.add(signs[v])
                    hits.append(tight[v])
                for w in graph[v]:
                    if w not in signs:
                        signs[w] = -signs[v]
                        stack.append(w)
                    elif signs[w] == signs[v]:
                        fixed = True
            if fixed or len(marks) == 2:
                forced.update(hits)
            else:
                free = True
        return free, forced

    def dependent(self, S, M):
        # In the displayed-square basis the Gram matrix is I. A nonzero
        # coefficient-preserving symmetric direction takes I to a singular
        # PSD matrix at a finite endpoint (choose either sign).
        return self.directions(self.labels(S, M, set(M)), ())[0]

    def quick(self, S, M):
        if not M:
            return True  # rectangle-free support has no free Gram entry
        if self.dependent(S, M):
            return False
        axis = {(a, b) for a, b in M
                if a // self.n == b // self.n or a % self.n == b % self.n}
        loose = set(M) - axis
        while loose:
            tick()
            _, forced = self.directions(self.labels(S, M, axis), loose)
            if not forced:
                return None  # independence in the displayed face is NOT enough
            axis.update(forced)
            loose.difference_update(forced)
        return True

    def edges(self, S):
        outside = self.all ^ sum(1 << a for a in S)
        ss = {monomial(a, b, self.n) for a, b in timed(combinations(S, 2))}
        hits = {}
        for a in bits(outside):
            hits[a] = sum(1 << i for i, b in enumerate(S)
                          if monomial(a, b, self.n) in ss)
        allowed = [0] * self.N
        for a, b in timed(combinations(bits(outside), 2)):
            # If some single u satisfies both hits, u*(u_a+u_b) is a
            # sum of two single-single products: an exact Gram direction.
            if not (hits[a] & hits[b]):
                allowed[a] |= 1 << b
                allowed[b] |= 1 << a
        return outside, allowed

    def matchings(self, S, length, rec):
        outside, allowed = self.edges(S)

        def visit(free, need, M):
            tick()
            rec["nodes"] += 1
            if need == 0:
                yield M
                return
            if free.bit_count() < 2 * need:
                return
            if M and len(M) % 4 == 0 and self.dependent(S, M):
                rec["dependent_subtrees"] += 1
                return  # adding displayed squares preserves reducibility
            a = min(bits(free), key=lambda x: ((allowed[x] & free).bit_count(), x))
            rest = free ^ (1 << a)
            options = rest & allowed[a]
            for axis_first in (True, False):
                for b in bits(options):
                    axis = a // self.n == b // self.n or a % self.n == b % self.n
                    if axis == axis_first:
                        yield from visit(rest ^ (1 << b), need - 1, M + ((a, b),))
            if rest.bit_count() >= 2 * need:
                yield from visit(rest, need, M)

        yield from visit(outside, length, ())

    def coefficient_system(self, S, M):
        active = sorted(set(S).union(x for e in M for x in e))
        idx = {x: i for i, x in enumerate(active)}
        matched = {tuple(sorted(e)) for e in M}
        eq = [([(i, i, 1)], 1) for i in range(len(active))]
        for group in timed(self.groups):
            terms = [(idx[a], idx[b], 1) for a, b in group if a in idx and b in idx]
            if terms:
                eq.append((terms, sum(e in matched for e in group)))
        return len(active), eq


# General exact real-feasibility fallback. Race two semidecisions rather
# than assuming that a real solution must have rational coefficients.
# eq consists of identities sum(c * dot(V[a],V[b])) == rhs, with c>0.
def words(base, length):
    w = [0] * length
    while True:
        tick()
        yield w
        for i in timed(range(length)):
            w[i] += 1
            if w[i] < base:
                break
            w[i] = 0
        else:
            return


def exact_irred(active, R, eq):
    tick()
    if R <= 1:
        return True  # R=0 is minimal; a nonempty display is nonzero
    k = R - 1
    # Strict reading: arbitrary REAL bilinear forms, including zero forms
    # for padding. All active coefficient vectors have norm one; inactive
    # vectors are zero. Rotate so vector 0 is e_0 and vector i has no
    # components past i (also valid for a dependent prefix).
    W, nv = [], 0
    for i in timed(range(active)):
        row = []
        for j in range(k):
            if j > i:
                row.append(0)
            elif i == 0:
                row.append(1)
            else:
                row.append(2 + nv)
                nv += 1
        W.append(row)

    def boxes():
        # Integer interval endpoints in units of 1/B. If infeasible, the
        # compact cube has a positive minimum maximum equation residual;
        # hence some finite uniform mesh excludes every box.
        B = 1
        while True:
            tick()
            for word in words(B, nv):
                intervals = [(0, 0), (B, B)]
                for v in timed(word):
                    lo = 2 * v - B
                    intervals.append((lo, lo + 2))
                possible = True
                for terms, rhs in timed(eq):
                    low = high = 0
                    for a, b, c in terms:
                        for u, v in zip(W[a], W[b]):
                            x, y = intervals[u]
                            z, t = intervals[v]
                            if u == v:
                                low += c * (0 if x <= 0 <= y else min(x*x, y*y))
                                high += c * max(x*x, y*y)
                            else:
                                p = (x*z, x*t, y*z, y*t)
                                low += c * min(p)
                                high += c * max(p)
                    if not low <= rhs * B * B <= high:
                        possible = False
                        break
                yield None
                if possible:
                    break
            else:
                yield True
                return
            B *= 2

    def algebraic():
        # A nonempty rational semialgebraic set has a real algebraic point.
        # Its coordinates lie in one real number field with an integral
        # primitive element. Integer scaling and translation isolate its
        # chosen conjugate in (-1,1), so its monic minimal polynomial has
        # opposite signs at the endpoints. All coordinates are polynomials
        # in that element divided by one positive integer. Divisibility by
        # ANY enumerated sign-changing p suffices; irreducibility of p is
        # unnecessary. Stream one word, never an assignment catalogue.
        def signed(u):
            return -(u // 2) if u % 2 == 0 else (u + 1) // 2

        for h in timed(count(1)):
            for d in timed(range(1, h + 1)):
                for pw in words(2*h + 1, d):
                    p = [signed(u) for u in pw]
                    at_minus = (-1)**d + sum(v * (-1)**i for i, v in enumerate(p))
                    if (1 + sum(p)) * at_minus >= 0:
                        yield None
                        continue
                    for den in timed(range(1, h + 1)):
                        for word in words(2*h + 1, d*nv):
                            vals = [[0]*d, [den] + [0]*(d-1)]
                            for i in timed(range(0, len(word), d)):
                                vals.append([signed(u) for u in word[i:i+d]])
                            ok = True
                            for terms, rhs in timed(eq):
                                f = [-rhs*den*den] + [0]*(2*d - 2)
                                for a, b, c in terms:
                                    for u, v in timed(zip(W[a], W[b])):
                                        if u == 0 or v == 0:
                                            continue
                                        for i, s in timed(enumerate(vals[u])):
                                            if s:
                                                for j, t in timed(enumerate(vals[v])):
                                                    f[i+j] += c*s*t
                                for i in timed(range(len(f)-1, d-1, -1)):
                                    if f[i]:
                                        for j, t in timed(enumerate(p)):
                                            f[i-d+j] -= f[i]*t
                                if any(f[:d]):
                                    ok = False
                                    break
                            if ok:
                                yield False
                                return
                            yield None

    no, yes = boxes(), algebraic()
    while True:
        tick()
        for g in (no, yes):
            answer = next(g)
            if answer is not None:
                return answer


def find_one(G, s, R, history):
    # First sweep cheap certificates so that one unresolved Gram matrix
    # cannot hide a later easy witness. Never count a deferral as a proof.
    for slow in (False, True):
        rec = dict(s=s, R=R, sweep="complete solver" if slow else "fast",
                   sets_entered=0, nodes=0, dependent_subtrees=0,
                   reducible=0, irreducible=0, deferred=0, result="incomplete")
        history.append(rec)
        for S in single_sets(G.m, G.n, s):
            tick()
            rec["sets_entered"] += 1
            rec["current_S"] = S
            for M in G.matchings(S, R-s, rec):
                tick()
                rec["testing_M"] = M
                ans = G.quick(S, M)
                if ans is None and slow:
                    active, eq = G.coefficient_system(S, M)
                    ans = exact_irred(active, R, eq)
                if ans is True:
                    rec["irreducible"] += 1
                    rec["result"] = "example"
                    return S, M
                rec["deferred" if ans is None else "reducible"] += 1
                del rec["testing_M"]
        rec["result"] = "sweep exhausted"
        if not rec["deferred"]:
            return None
    raise AssertionError("unresolved exact decision")


# Independent verifier: a different single-set traversal, raw partial
# matchings (no forbidden-edge or dependent-subtree filters), and fresh
# polynomial coefficient calculations. The general fallback here tests P
# by evaluation, not by using the searcher's rectangle equations.
def verify_sets(m, n, total):
    def go(rows, left, cap):
        tick()
        h = m - len(rows)
        if not h:
            if not left:
                yield cells(rows, n)
            return
        if left > h*cap:
            return
        used = sum(pairs(v.bit_count()) for v in rows)
        if used + pair_cost(h, left) > pairs(n):
            return
        for v in timed(range(1 << n)):
            k = v.bit_count()
            if k > min(cap, left) or left-k > (h-1)*k:
                continue
            if not rows and v != (1 << k)-1:
                continue
            if rows and k == cap and v < rows[-1]:
                continue
            if any((w & v).bit_count() >= 2 for w in rows):
                continue
            yield from go(rows+(v,), left-k, k)

    yield from go((), total, n)


def verify_matchings(pool, length):
    def pair_up(seq):
        tick()
        if not seq:
            yield ()
        else:
            for j in timed(range(1, len(seq))):
                for tail in pair_up(seq[1:j] + seq[j+1:]):
                    tick()
                    yield ((seq[0], seq[j]),) + tail

    for used in timed(combinations(pool, 2*length)):
        yield from pair_up(used)


def direct_decision(m, n, S, M):
    tick()
    active = sorted(list(S) + [a for e in M for a in e])
    R = len(S) + len(M)
    if (min(m, n) < 3 or len(set(active)) != len(active)
            or any(not 0 <= a < m*n for a in active)
            or any(len(e) != 2 for e in M)):
        raise ValueError("invalid verification configuration")
    points = set(divmod(a, n) for a in S)
    for (i, j), (k, l) in timed(combinations(points, 2)):
        if i != k and j != l and (i, l) in points and (k, j) in points:
            raise ValueError("rectangle in verification singles")
    if R <= 1:
        return True

    def eliminate(joined):
        # Expand products of monomials directly. Look for homogeneous
        # perturbations of a unit-diagonal Gram matrix. Independent sparse
        # rational elimination, with one parameter per nonpivot variable.
        lab = {a: a for a in active}
        for a, b in joined:
            lab[b] = a
        rows, variables = {}, set()
        for a, b in timed(combinations(active, 2)):
            x, y = sorted((lab[a], lab[b]))
            if x == y:
                continue
            v = (x, y)
            variables.add(v)
            i, j = divmod(a, n)
            k, l = divmod(b, n)
            key = tuple(sorted((i, k))) + tuple(sorted((j, l)))
            row = rows.setdefault(key, {})
            row[v] = row.get(v, 0) + 1
        piv = {}
        for row in timed(rows.values()):
            while row:
                tick()
                v = max(row)
                c = row.pop(v)
                if v not in piv:
                    piv[v] = {u: -Fraction(t, c) for u, t in row.items()}
                    break
                for u, t in piv[v].items():
                    row[u] = row.get(u, 0) + c*t
                    if not row[u]:
                        del row[u]
        expr = {}
        for v in timed(sorted(variables)):
            if v not in piv:
                expr[v] = (v, 1)
            elif not piv[v]:
                expr[v] = (None, 0)
            else:
                # A row initially has at most two terms; substituting a
                # pivot with at most one RHS term preserves that property.
                ((u, c),) = piv[v].items()
                root, t = expr[u]
                expr[v] = (root, c*t)
        return expr, len(piv) < len(variables)

    all_edges = set(M)
    if eliminate(all_edges)[1]:
        return False
    joined = set()
    while joined != all_edges:
        tick()
        expr, _ = eliminate(joined)
        data = {e: expr[tuple(sorted(e))] for e in all_edges - joined}
        signs = {}
        for root, t in data.values():
            signs.setdefault(root, set()).add(t > 0)
        new = {e for e, (root, t) in data.items()
               if not t or len(signs[root]) == 2}
        if not new:
            break
        joined.update(new)
    if joined == all_edges:
        return True

    # Quadratics are determined by values on e_i and e_i+e_j.
    # Apply this fact independently in the two variable groups.
    index = {a: i for i, a in enumerate(active)}
    eq = []
    for i, k in timed(combinations_with_replacement(range(m), 2)):
        for j, l in timed(combinations_with_replacement(range(n), 2)):
            tile = {i*n+j, i*n+l, k*n+j, k*n+l}
            rhs = sum(a in tile for a in S)
            rhs += sum((int(a in tile) + int(b in tile))**2 for a, b in M)
            ids = sorted(index[a] for a in tile if a in index)
            terms = [(a, b, 1 if a == b else 2)
                     for a, b in combinations_with_replacement(ids, 2)]
            if terms:
                eq.append((terms, rhs))
    return exact_irred(len(active), R, eq)


def verify(m, n, z, L, restricted, over, progress):
    S, M = restricted
    if len(S) != z or len(S)+len(M) != L or not direct_decision(m, n, S, M):
        raise AssertionError("restricted lower bound failed direct verification")
    H = m*n + z - 2*L
    if (H <= 4) != (over is not None):
        raise AssertionError("incorrect refutation branch")
    # Any larger rectangle-free set would have a subset of size z+1.
    progress["stage"] = "exclude z+1 singles"
    if next(verify_sets(m, n, z+1), None) is not None:
        raise AssertionError("incorrect single maximum")
    if over is not None:
        T, E = over
        if len(T)+len(E) <= L or not direct_decision(m, n, T, E):
            raise AssertionError("overtake failed direct verification")

    # Heredity: if deleting a displayed square gave a reducible
    # subconfiguration, adding it back would reduce the original as well.
    # Since s<=z<=L, delete PAIRS ONLY to get exactly L+1 at the same s.
    sizes = (z,) if over is not None else range(z, -1, -1)
    progress["stage"] = "exclude irreducibles at L+1"
    slices = progress["slices"] = []
    for s in timed(sizes):
        length = L + 1 - s
        rec = dict(s=s, pairs=length, sets=0, matchings=0)
        slices.append(rec)
        if 2*length > m*n-s:
            rec["proof"] = "insufficient cells"
            continue
        for T in verify_sets(m, n, s):
            tick()
            rec["sets"] += 1
            pool = tuple(a for a in range(m*n) if a not in T)
            for E in verify_matchings(pool, length):
                tick()
                if direct_decision(m, n, T, E):
                    raise AssertionError("claimed upper bound failed direct verification")
                rec["matchings"] += 1
        rec["proof"] = "raw partial matching enumeration exhausted"
    progress["stage"] = "verified"
    return dict(m=m, n=n, cell_encoding="zero-based row*n+column",
                z=z, L=L, H=H, restricted=dict(S=S, M=M),
                overtake=None if over is None else dict(S=over[0], M=over[1]),
                exhaustive_verification=progress)


def search(m, n, report):
    G = Grid(m, n)
    report["z_search"] = zs = {"excluded_down_from": m*n, "excluded_sizes": []}
    for z in timed(range(m*n, -1, -1)):
        zs["testing"] = z
        S = next(single_sets(m, n, z), None)
        if S is not None:
            break
        zs["excluded_sizes"].append(z)
    else:
        raise AssertionError("even the empty set was missed")
    del zs["testing"]
    report["z"] = z

    # Get a cheap certified restricted lower bound before upper-bound work.
    # Within-axis pairs are forced in EVERY representation by norm equality.
    low_M, taken = (), set(S)
    report["warmup"] = warm = dict(S=S, M=low_M, axis_pairs_tried=0)
    for a, b in timed(combinations(range(G.N), 2)):
        if a in taken or b in taken or (a//n != b//n and a%n != b%n):
            continue
        trial = low_M + ((a, b),)
        if not G.dependent(S, trial):
            low_M = trial
            taken.update((a, b))
            warm["M"] = low_M
        warm["axis_pairs_tried"] += 1

    restricted = S, low_M
    low = z + len(low_M)
    history = report["target_queries"] = []
    for R in timed(range((G.N+z)//2, low, -1)):
        example = find_one(G, z, R, history)
        if example is not None:
            restricted = example
            break
    L = len(restricted[0]) + len(restricted[1])
    H = G.N + z - 2*L
    report.update(L=L, H=H)
    over = None
    for s in timed(range(z-1, max(0, 2*(L+1)-G.N)-1, -1)):
        over = find_one(G, s, L+1, history)
        if over is not None:
            break
    if (over is not None) == (H >= 5):
        report["grid_result"] = "equivalence holds"
        return None
    report["grid_result"] = "apparent refutation pending independent verification"
    progress = report["verification"] = {}
    witness = verify(m, n, z, L, restricted, over, progress)
    report["grid_result"] = "verified refutation"
    return witness


def main():
    # Strict domain: both dimensions at least three, distinct cells,
    # disjoint unordered pairs outside S, with unused cells permitted.
    # Transposition changes none of the quantities. Start beyond width 7.
    history = []
    witness = None
    status = "none_found"
    note = "All three requested new grids were exhausted without a refutation."
    try:
        for m, n in timed(((8, 8), (9, 8), (9, 9))):
            report = dict(m=m, n=n)
            history.append(report)
            witness = search(m, n, report)
            if witness is not None:
                status = "counterexample"
                note = "Independent verification establishes that the two sides of the equivalence differ."
                break
    except Deadline:
        note = "The wall-time cutoff was reached without a verified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = "Computation failed: " + type(exc).__name__ + ": " + str(exc)
    checked = (
        "Increasing-area grids; within each target the counters describe the "
        "deterministic DFS prefix in this script, including symmetry and proven "
        "subtree cuts; reducible/irreducible/deferred count completed leaf tests "
        "in that sweep only, and an incomplete sweep proves no upper bound: "
        + json.dumps(history, separators=(",", ":"))
    )
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note),
                     separators=(",", ":")))


if __name__ == "__main__":
    main()
```
