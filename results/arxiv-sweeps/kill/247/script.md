```python
import time

START = time.monotonic()
import json

# Reserve time for independent verification and final JSON serialization.
deadline = START + 860
MAX_M = 22
CACHE_CAP = 32


class TimeUp(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise TimeUp


popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


# Search only two-edge joins. This loses no graph in the stated domain:
# Let {u,v} be a separating vertex pair. Every component after deletion
# attaches to both u and v, since neither alone separates. A component with
# two attachment edges gives a two-edge cut with connected shores. Otherwise
# there are exactly two components with three attachments each. Put u and v
# with their respective majority components (necessarily different); again
# exactly two edges cross and both shores are connected.
#
# On either shore, 3*(|X|-|Y|) is the difference of the numbers of cut
# endpoints in X and Y. Thus each shore is balanced and has one endpoint
# in each part. A shore of part size s has 3*s-1 internal edges, so s >= 3.
#
# By repeated Hall matchings, the cubic bipartite graph decomposes into three
# perfect matchings. Every perfect matching uses both cut edges or neither,
# by shore balance. Number one noncrossing matching diagonally. The second
# noncrossing matching is a permutation P; the third is Q. Contracting the
# diagonal, regard P and Q as directed arcs from row index to column index.
# An even simple directed cycle gives a negative permutation term with the
# rest diagonal. Conversely, without such a cycle every nonzero term is
# positive. The diagonal itself is positive, so this tests |det|=per exactly.


def odd_parts(total, least=3):
    """Stream nondecreasing partitions into possible P-cycle lengths."""
    tick()
    if total == 0:
        yield ()
        return
    for s in range(least, total + 1, 2):
        tick()
        if total != s and total - s < s:
            continue
        for rest in odd_parts(total - s, s):
            tick()
            yield (s,) + rest


def has_path(out, u, target, parity, seen):
    """Simple directed path of specified length parity; seen includes u."""
    tick()
    if u == target:
        return parity == 0
    choices = out[u] & ~seen
    end = 1 << target
    if parity == 1 and choices & end:
        return True
    choices &= ~end
    while choices:
        tick()
        bit = choices & -choices
        choices ^= bit
        if has_path(out, bit.bit_length() - 1, target, 1 - parity, seen | bit):
            return True
    return False


def shores_with_cycles(n, lengths):
    # Index 0 is the entry (missing internal Q column). One row, the exit,
    # lacks an internal Q arc. Adding exit->entry *for the reachability
    # argument only* makes a connected balanced digraph, hence a strongly
    # connected one. Simple paths from entry never need that added arc.
    # Therefore all P-cycles can be discovered going forwards from entry.
    tick()
    full = (1 << n) - 1
    out = [0] * n
    legal = [0] * n
    block = {}
    next_root = [0] * n
    previous = {}
    frontier = base = 0

    for h, s in enumerate(lengths):
        tick()
        block[base] = ((1 << s) - 1) << base
        if h:
            if s in previous:
                next_root[previous[s]] = 1 << base
            else:
                frontier |= 1 << base
            previous[s] = base
        for k in range(s):
            tick()
            i = base + k
            out[i] = 1 << (base + (k + 1) % s)
            forbidden = 1 | (1 << i) | out[i]
            # An even forward offset on this odd P-cycle leaves an odd
            # return path, so this Q chord would close an even cycle.
            for d in range(2, s, 2):
                tick()
                forbidden |= 1 << (base + (k + d) % s)
            legal[i] = full & ~forbidden
        base += s

    def grow(todo, known, roots, free, exit_row):
        tick()
        if not todo:
            if known != full:
                return
            if exit_row < 0 or free:
                raise ArithmeticError("inconsistent partial permutation")
            even = has_path(out, 0, exit_row, 0, 1)
            odd = has_path(out, 0, exit_row, 1, 1)
            if not (even or odd):
                raise ArithmeticError("discovered exit is unreachable")
            # A crossing cycle uses both cut arcs and one entry-to-exit
            # path per shore. Its length is odd iff the path parities differ.
            # A shore with both parities cannot have any admissible partner.
            if even != odd:
                rows = tuple(mask | (1 << i) for i, mask in enumerate(out))
                yield int(odd), exit_row, rows
            return

        row_bit = todo & -todo
        i = row_bit.bit_length() - 1
        todo ^= row_bit
        if exit_row < 0:
            yield from grow(todo, known, roots, free, i)

        choices = legal[i] & free & (known | roots)
        while choices:
            tick()
            bit = choices & -choices
            choices ^= bit
            j = bit.bit_length() - 1
            if known & bit and has_path(out, j, i, 1, bit):
                continue
            out[i] |= bit
            if known & bit:
                yield from grow(todo, known, roots, free ^ bit, exit_row)
            else:
                # On first entering an unnamed cycle, rotate it to start at
                # the target and use the first unused block of its length.
                # Previously unseen blocks have only P arcs, so no return
                # path to i is possible at this step.
                group = block[j]
                yield from grow(todo | group, known | group,
                                (roots ^ bit) | next_root[j], free ^ bit, exit_row)
            out[i] ^= bit

    yield from grow(block[0], block[0], frontier, full ^ 1, -1)


def raw_shores(n):
    for first in range(3, n + 1, 2):
        tick()
        for rest in odd_parts(n - first):
            tick()
            yield from shores_with_cycles(n, (first,) + rest)


# Cache a complete stream only if it fits a fixed small cap. For larger
# streams retain just the two parity-presence bits, and regenerate as needed.
small = {}
kinds = {}


def shores(n):
    tick()
    if n in small:
        for item in small[n]:
            tick()
            yield item
        return
    saved = []
    mask = 0
    for item in raw_shores(n):
        tick()
        mask |= 1 << item[0]
        if saved is not None:
            if len(saved) < CACHE_CAP:
                saved.append(item)
            else:
                saved = None
        yield item
    kinds[n] = mask
    if saved is not None:
        small[n] = tuple(saved)


def joins(a, b):
    tick()
    if a not in kinds:
        for _ in shores(a):
            tick()
    if not kinds[a] or (a == b and kinds[a] != 3):
        return
    for right in shores(b):
        tick()
        want = 1 - right[0]
        if not (kinds[a] & (1 << want)) or (a == b and right[0] == 0):
            continue
        for left in shores(a):
            tick()
            if left[0] == want:
                yield left, right


def assemble(left, right):
    _, u, first = left
    _, v, second = right
    a = len(first)
    rows = list(first) + [r << a for r in second]
    rows[u] |= 1 << a
    rows[a + v] |= 1
    m = len(rows)
    adj = [[] for _ in range(2 * m)]
    for i, mask in enumerate(rows):
        tick()
        while mask:
            tick()
            bit = mask & -mask
            mask ^= bit
            j = m + bit.bit_length() - 1
            adj[i].append(j)
            adj[j].append(i)
    if any(len(ns) != 3 for ns in adj):
        raise ArithmeticError("join is not cubic")
    return rows, adj, (u, a + v)


def exactly_two(adj, cut):
    # Strict reading: connected, no singleton cut, and a genuine two-cut.
    # The two exit rows are a proposed cut, not an assumed connectivity value.
    full = (1 << len(adj)) - 1
    near = [sum(1 << v for v in ns) for ns in adj]

    def connected(banned):
        tick()
        allowed = full & ~banned
        seen = todo = allowed & -allowed
        while todo:
            tick()
            bit = todo & -todo
            new = near[bit.bit_length() - 1] & allowed & ~seen
            todo = (todo ^ bit) | new
            seen |= new
        return seen == allowed

    if not connected(0) or connected((1 << cut[0]) | (1 << cut[1])):
        return False
    for i in range(len(adj)):
        tick()
        if not connected(1 << i):
            return False
    return True


# Constant-size star relation on one-hot colours. Strictly use the open
# neighbourhood: both other colours must occur, not necessarily just once.
BITS = (1, 2, 4)
STARS = tuple((c, a, b, d) for c in BITS for a in BITS for b in BITS
              for d in BITS if (a | b | d) == (7 ^ c))


def admits_fall(adj):
    stars = [(i, *ns) for i, ns in enumerate(adj)]
    initial = [7] * len(adj)
    # Any properly coloured edge can be renamed to colours 1 and 2.
    initial[0], initial[adj[0][0]] = 1, 2

    def solve(dom):
        tick()
        changed = True
        while changed:
            tick()
            changed = False
            for i, j, k, l in stars:
                tick()
                di, dj, dk, dl = dom[i], dom[j], dom[k], dom[l]
                si = sj = sk = sl = 0
                for c, a, b, d in STARS:
                    if di & c and dj & a and dk & b and dl & d:
                        si |= c
                        sj |= a
                        sk |= b
                        sl |= d
                if not si:
                    return False
                if (si, sj, sk, sl) != (di, dj, dk, dl):
                    dom[i], dom[j], dom[k], dom[l] = si, sj, sk, sl
                    changed = True

        best = -1
        for i, mask in enumerate(dom):
            tick()
            if mask & (mask - 1):
                best = i
                if popcount(mask) == 2:
                    break
        if best < 0:
            return True
        for bit in BITS:
            tick()
            if dom[best] & bit:
                branch = dom[:]
                branch[best] = bit
                if solve(branch):
                    return True
        return False

    return solve(initial)


def direct_fall_refutation(rows, cols):
    # Independent exhaustive proof on X alone; no symmetry fixing, domain
    # propagation, or use of STARS. Once a Y triple is assigned it must use
    # exactly two colours, and the missing colour is forced at Y.
    m = len(rows)
    order = []
    pending = set(range(m))
    assigned_at_y = [0] * m
    while pending:
        tick()

        def score(i):
            counts = [assigned_at_y[j] for j in rows[i]]
            return counts.count(2), sum(counts), -i

        i = max(pending, key=score)
        order.append(i)
        pending.remove(i)
        for j in rows[i]:
            assigned_at_y[j] += 1

    pos = {v: d for d, v in enumerate(order)}
    y_depth = [max(pos[i] for i in ns) for ns in cols]
    ready_y = [[] for _ in order]
    ready_x = [[] for _ in order]
    for j, d in enumerate(y_depth):
        tick()
        ready_y[d].append(j)
    for i, ns in enumerate(rows):
        tick()
        ready_x[max(y_depth[j] for j in ns)].append(i)

    xc, yc = [0] * m, [0] * m
    closed = [0] * (m + 1)
    colours = {1, 2, 3}

    def visit(d):
        tick()
        if d == m:
            raise ValueError("independent verification found a fall colouring")
        for c in (1, 2, 3):
            tick()
            xc[order[d]] = c
            bad = False
            for j in ready_y[d]:
                tick()
                used = {xc[i] for i in cols[j]}
                if len(used) != 2:
                    bad = True
                    break
                yc[j] = 6 - sum(used)
            if not bad:
                for i in ready_x[d]:
                    tick()
                    if {yc[j] for j in rows[i]} != colours - {xc[i]}:
                        bad = True
                        break
            if bad:
                closed[d + 1] += 1
            else:
                visit(d + 1)

    visit(0)
    covered = sum(count * 3 ** (m - d) for d, count in enumerate(closed))
    if covered != 3 ** m:
        raise ArithmeticError("refutation does not cover every X assignment")
    # Rebuildable ternary prefix proof, rather than an exponential leaf list.
    return {
        "x_order": order,
        "branch_colours": [1, 2, 3],
        "closure_rule": (
            "Close at the first depth where a complete Y triple does not "
            "use exactly two colours, or an X vertex whose three Y triples "
            "are complete does not see exactly the two colours other than "
            "its own when each Y takes its triple's missing colour."
        ),
        "closed_prefixes_by_length": closed,
        "full_assignments_covered": covered,
    }


def verify(rows):
    # Take only the explicit row supports. Do not trust the matching, cycle
    # pruning, cut, or colouring solver used to generate this candidate.
    tick()
    m = len(rows)
    cols = [[] for _ in rows]
    for i, ns in enumerate(rows):
        tick()
        if len(ns) != 3 or len(set(ns)) != 3:
            raise ValueError("invalid row degree or repeated edge")
        for j in ns:
            if type(j) is not int or not 0 <= j < m:
                raise ValueError("invalid column index")
            cols[j].append(i)
    if any(len(ns) != 3 for ns in cols):
        raise ValueError("invalid column degree")
    graph = [[m + j for j in ns] for ns in rows] + cols
    vertices = set(range(2 * m))

    def connected_without(gone):
        tick()
        remaining = vertices - gone
        wave = {min(remaining)}
        while wave:
            tick()
            remaining -= wave
            wave = {v for u in wave for v in graph[u] if v in remaining}
        return not remaining

    if not connected_without(set()):
        raise ValueError("disconnected candidate")
    for u in range(2 * m):
        tick()
        if not connected_without({u}):
            raise ValueError("candidate has a cut vertex")
    cut = None
    for u in range(2 * m):
        tick()
        for v in range(u + 1, 2 * m):
            tick()
            if not connected_without({u, v}):
                cut = [u, v]
                break
        if cut is not None:
            break
    if cut is None:
        raise ValueError("candidate has no separating pair")

    # Direct permanent and Leibniz determinant: stream precisely the nonzero
    # permutation terms. Earlier columns greater than j give new inversions.
    terms = [0, 0]

    def match(i, used, sign_bit):
        tick()
        if i == m:
            terms[sign_bit] += 1
            return
        for j in rows[i]:
            tick()
            bit = 1 << j
            if not (used & bit):
                inversions = popcount(used >> (j + 1))
                match(i + 1, used | bit, sign_bit ^ (inversions & 1))

    match(0, 0, 0)
    det = terms[0] - terms[1]
    per = terms[0] + terms[1]
    if abs(det) != per:
        raise ValueError("candidate is not det-extremal")
    proof = direct_fall_refutation(rows, cols)
    return {
        "m": m,
        "B_row_supports_zero_based": rows,
        "vertex_labels": "X_i=i and Y_j=m+j, with zero-based indices",
        "separating_pair": cut,
        "determinant": det,
        "permanent": per,
        "fall_unsat_prefix_proof": proof,
    }


def run():
    global deadline
    last_m = 2
    current = split = None
    last_a = 2
    processed = 0
    verifying = False

    def result(status, witness, note):
        coverage = ("All domain graphs for 3 <= m <= %d" % last_m
                    if last_m >= 3 else "No completed part size")
        if current is not None:
            coverage += "; at m=%d" % current
            if last_a >= 3:
                coverage += ", complete for smaller shore sizes 3 <= a <= %d" % last_a
            else:
                coverage += ", no completed shore-size split"
            if split is not None:
                coverage += (", plus the first %d compatible joins emitted for "
                             "a=%d in generator order" % (processed, split))
        coverage += " (shore sizes count vertices in one part; joins may repeat graphs)"
        return {"status": status, "checked": coverage, "witness": witness, "note": note}

    try:
        # No exhaustive range was reported; start with the smallest possible
        # part size, and test the cheaper, smaller shore before its partner.
        for m in range(3, MAX_M + 1):
            current, last_a, split = m, 2, None
            tick()
            for a in range(3, m // 2 + 1):
                split, processed = a, 0
                tick()
                for left, right in joins(a, m - a):
                    tick()
                    masks, adj, cut = assemble(left, right)
                    if exactly_two(adj, cut) and not admits_fall(adj):
                        verifying = True
                        deadline = START + 890
                        rows = [[j for j in range(m) if mask & (1 << j)]
                                for mask in masks]
                        witness = verify(rows)
                        processed += 1
                        return result("counterexample", witness,
                                      "Independent definition-based verification succeeded.")
                    processed += 1
                last_a, split = a, None
            last_m, current = m, None
        return result("none_found", None, "The requested part-size range was exhausted.")
    except TimeUp:
        if verifying:
            return result("error", None, "Independent verification timed out before a witness was certified.")
        return result("none_found", None, "The time budget expired and no unfinished join is counted.")
    except Exception as exc:
        return result("error", None, "%s: %s." % (type(exc).__name__, exc))


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":")), flush=True)
```
