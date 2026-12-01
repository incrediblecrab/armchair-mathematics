```python
import time

START = time.monotonic()
DEADLINE = START + 860
VERIFY_DEADLINE = START + 882

import json
from functools import lru_cache


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Deadline


# Rows are outgoing-neighbor bitmasks. The code digit at j has bit i set
# exactly when i < j and i -> j. The representative has least code over
# all vertex orders, comparing the sequence of digits lexicographically.
def has_order(rows, code, smaller):
    n = len(rows)
    prefix = []

    def visit(left):
        tick()
        if not left:
            return not smaller
        candidates = left
        digit = code[len(prefix)]
        for i in range(len(prefix) - 1, -1, -1):
            outgoing = rows[prefix[i]]
            if digit & (1 << i):
                if smaller and candidates & ~outgoing:
                    return True  # Any completion now has a smaller code.
                candidates &= outgoing
            else:
                candidates &= ~outgoing
            if not candidates:
                return False
        while candidates:
            tick()
            bit = candidates & -candidates
            candidates ^= bit
            prefix.append(bit.bit_length() - 1)
            found = visit(left ^ bit)
            prefix.pop()
            if found:
                return True
        return False

    return visit((1 << n) - 1)


def types(n):
    # Every prefix of a least code is least: otherwise relabel just that
    # prefix to improve the full code. Thus no catalogue is needed.
    def extend(rows, code):
        tick()
        m = len(rows)
        if m == n:
            yield rows, code
            return
        bit = 1 << m
        for digit in range(bit):
            tick()
            child = tuple(
                r | bit if digit & (1 << i) else r
                for i, r in enumerate(rows)
            ) + ((bit - 1) ^ digit,)
            c = code + (digit,)
            if not any(c) or not has_order(child, c, smaller=True):
                yield from extend(child, c)

    yield from extend((), ())


@lru_cache(maxsize=64)
def self_dual(rows, code):
    full = (1 << len(rows)) - 1
    converse = tuple(full ^ (1 << i) ^ r for i, r in enumerate(rows))
    return has_order(converse, code, smaller=False)


@lru_cache(maxsize=64)
def processing_order(rows):
    # Put cyclic triples early. This changes only the branching order.
    n = len(rows)
    triples = []
    for i in range(n):
        tick()
        for j in range(i + 1, n):
            for h in range(j + 1, n):
                if ((rows[i] >> j) & 1) == ((rows[j] >> h) & 1) == ((rows[h] >> i) & 1):
                    triples.append((1 << i) | (1 << j) | (1 << h))
    order = []
    used = 0
    while len(order) < n:
        tick()
        best = None
        for v in range(n):
            bit = 1 << v
            if used & bit:
                continue
            hits = [0, 0, 0]
            for t in triples:
                if t & bit:
                    hits[bin(t & used).count("1")] += 1
            key = (hits[2], hits[1], hits[0], -v)
            if best is None or key > best:
                best, choice = key, v
        order.append(choice)
        used |= 1 << choice
    return tuple(order)


def assignment(rows, order, k):
    """Return labels indexed by original vertex, or None iff inv > k."""
    n = len(rows)
    if not n:
        return ()
    incoming = tuple(
        sum(1 << i for i in range(d) if rows[order[i]] & (1 << v))
        for d, v in enumerate(order)
    )
    labels = [0] * n

    def visit(d, columns, ties, cuts):
        tick()
        # cuts lists all prefix masks of the unique current topological
        # order. A new vertex fits iff its predecessor mask is such a cut.
        flips = 0
        bit = 1 << d
        for g in range(1 << k):
            tick()
            x = g ^ (g >> 1)
            if g:
                flips ^= columns[(g & -g).bit_length() - 1]
            # Inversion columns may be permuted. Sort their histories
            # lexicographically, breaking only ties at this new row.
            if (x >> 1) & ~x & ties:
                continue
            pred = incoming[d] ^ flips
            if pred not in cuts:
                continue
            labels[order[d]] = x
            if d + 1 == n:
                return True
            pos = cuts.index(pred)
            new_cuts = cuts[:pos + 1] + tuple(s | bit for s in cuts[pos:])
            new_cols = tuple(
                c | bit if x & (1 << j) else c for j, c in enumerate(columns)
            )
            if visit(d + 1, new_cols, ties & ~(x ^ (x >> 1)), new_cuts):
                return True
        return False

    ok = visit(0, (0,) * k, ((1 << k) - 1) >> 1, (0,))
    return tuple(labels) if ok else None


@lru_cache(maxsize=64)
def part_inv(rows):
    # At most n-1 inversions suffice: in the remaining tournament invert
    # a vertex together with its in-neighbors to make it a source, then
    # leave it untouched and continue.
    for k in range(max(1, len(rows))):
        tick()
        if assignment(rows, processing_order(rows), k) is not None:
            return k
    raise ArithmeticError("component inversion upper bound failed")


def disagreement(A, ac, B, bc):
    # Strict domain: arbitrary finite tournaments, including empty,
    # transitive, disconnected-in-the-strong-sense, or isomorphic parts.
    # A transitive part costs nothing in either order, by restriction
    # and extension. Its least code consists entirely of zero digits.
    if not any(ac) or not any(bc) or ac == bc:
        return None
    # Reversing every arc preserves inv and reverses the order of the parts.
    if self_dual(A, ac) and self_dual(B, bc):
        return None

    a, b = len(A), len(B)
    ia, ib = part_inv(A), part_inv(B)
    pa = processing_order(A)
    pb = tuple(a + i for i in processing_order(B))
    order = pb + pa if ib >= ia else pa + pb
    am, bm = (1 << a) - 1, ((1 << b) - 1) << a
    ab = tuple(r | bm for r in A) + tuple(r << a for r in B)
    ba = A + tuple((r << a) | am for r in B)

    # Restriction gives the common lower bound. Separate optimal families
    # give the common upper bound. Empty inversion subsets allow padding,
    # so k-bit feasibility tests inv <= k, not inv == k.
    for k in range(max(ia, ib), ia + ib):
        tick()
        x = assignment(ab, order, k)
        y = assignment(ba, order, k)
        if (x is None) != (y is None):
            return k, x is not None, x if x is not None else y, order
        if x is not None:
            break
    return None


def arc_document(rows):
    n = len(rows)
    return {"n": n, "arcs": [[u, v] for u in range(n) for v in range(n)
                              if rows[u] & (1 << v)]}


# Independent verification starts from the actual arc lists to be printed.
def rebuild(A, B, forward):
    a, b = A["n"], B["n"]
    rows = [0] * (a + b)

    def add(u, v):
        if u == v or rows[u] & (1 << v) or rows[v] & (1 << u):
            raise ValueError("loop or repeated vertex pair in witness")
        rows[u] |= 1 << v

    for doc, offset in ((A, 0), (B, a)):
        m = doc["n"]
        if m < 0 or len(doc["arcs"]) != m * (m - 1) // 2:
            raise ValueError("invalid tournament size or arc count")
        for u, v in doc["arcs"]:
            tick()
            if not (0 <= u < m and 0 <= v < m):
                raise ValueError("arc endpoint outside its part")
            add(offset + u, offset + v)
    for u in range(a):
        tick()
        for v in range(a, a + b):
            if forward:
                add(u, v)
            else:
                add(v, u)
    return rows


def verify_feasible(rows, k, labels):
    n = len(rows)
    if len(labels) != n or any(not 0 <= x < (1 << k) for x in labels):
        raise ValueError("invalid inversion membership vector")
    for j in range(k):
        tick()
        subset = [v for v in range(n) if labels[v] & (1 << j)]
        for i, u in enumerate(subset):
            for v in subset[i + 1:]:
                rows[u] ^= 1 << v
                rows[v] ^= 1 << u
    live = (1 << n) - 1
    topo = []
    while live:
        tick()
        for v in range(n):
            bit = 1 << v
            if live & bit and rows[v] & live == live ^ bit:
                topo.append(v)
                live ^= bit
                break
        else:
            raise ArithmeticError("the proposed inversions leave a cycle")
    return topo


def verify_infeasible(rows, k, order):
    # Replayable exhaustive cover, without column symmetry, Gray codes,
    # topological cuts, or calls to the search solver. Each rejected prefix
    # certifies a whole cylinder of assignments by one explicit triangle.
    n = len(rows)
    if k < 0 or sorted(order) != list(range(n)):
        raise ValueError("invalid certificate parameters")
    labels = [0] * n
    leaves = {}

    def visit(d, out):
        tick()
        if d == n:
            raise ArithmeticError("an acyclic assignment exists in the claimed infeasible order")
        v = order[d]
        full = (1 << d) - 1
        base = sum(1 << i for i in range(d) if rows[v] & (1 << order[i]))
        for x in range(1 << k):
            tick()
            wins = base
            for i in range(d):
                common = labels[i] & x
                while common:
                    wins ^= 1 << i  # One reversal for each shared subset.
                    common &= common - 1
            losses = full ^ wins
            for i in range(d):
                js = out[i] & losses
                if wins & (1 << i) and js:
                    j = (js & -js).bit_length() - 1
                    triangle = (v, order[i], order[j])
                    leaves[triangle] = leaves.get(triangle, 0) + 1
                    break
            else:
                # The old prefix is acyclic; any new triangle must use v.
                # A shortest directed cycle in a tournament is a triangle.
                labels[d] = x
                extended = tuple(r | (1 << d) if losses & (1 << i) else r
                                 for i, r in enumerate(out)) + (wins,)
                visit(d + 1, extended)

    visit(0, ())
    depth = {v: i + 1 for i, v in enumerate(order)}
    covered = 0
    histogram = []
    for (v, u, w), count in sorted(leaves.items()):
        tick()
        covered += count << (k * (n - depth[v]))
        histogram.append([v, u, w, count])
    if covered != 1 << (k * n):
        raise ArithmeticError("triangle certificates do not cover every assignment")
    return {
        "result": "infeasible",
        "vertex_order": order,
        "replay": "Branch on every label 0..2^k-1; prune at the first cyclic prefix, "
                  "using its new vertex v and the first pair (u,w) in prefix-position "
                  "order with v->u->w->v after inversions.",
        "triangle_prefix_counts_v_u_w_count": histogram,
        "full_assignments_covered": covered,
    }


def certify(A, B, candidate):
    k, forward, labels, order = candidate
    ad, bd = arc_document(A), arc_document(B)
    topo = verify_feasible(rebuild(ad, bd, forward), k, labels)
    proof = verify_infeasible(rebuild(ad, bd, not forward), k, order)
    ab, ba = "A->B", "B->A"
    return {
        "A": ad, "B": bd, "k": k,
        "indexing": "Part arcs use local zero-based indices; in both joins B is offset by |A|.",
        "feasible": {
            "join": ab if forward else ba,
            "labels_by_vertex": labels,
            "topological_order_after_inversions": topo,
        },
        "infeasible": {"join": ba if forward else ab, **proof},
    }


def main():
    global DEADLINE
    done = []
    active = None
    count = 0
    verifying = False

    def result(status, witness, note):
        checked = (
            "Every transitive-part case is settled analytically at all sizes. "
            "Complete size blocks (|A|,|B|):pair_count: " + (", ".join(done) or "none")
        )
        if active is not None:
            checked += f"; additionally the first {count} pairs at {active}"
        checked += (
            ". Block order is increasing (code(B),code(A)), requiring code(A)<=code(B) "
            "at equal sizes, up to relabelling and exchange of parts. Each code is the "
            "lexicographically least sequence (sum_{i<j and i->j} 2^i)_j over vertex orders."
        )
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        # Below size three every part is transitive. No previously checked
        # computational range was specified. Start with the smallest joins,
        # then the smallest maximum part size at equal total size.
        for total in range(6, 17):
            for b in range((total + 1) // 2, 9):
                tick()
                a = total - b
                if a < 3:
                    continue
                active, count = (a, b), 0
                for B, bc in types(b):
                    tick()
                    for A, ac in types(a):
                        tick()
                        candidate = disagreement(A, ac, B, bc)
                        if candidate is not None:
                            verifying = True
                            DEADLINE = VERIFY_DEADLINE
                            witness = certify(A, B, candidate)
                            count += 1
                            return result("counterexample", witness,
                                          "One join is feasible at k and every assignment "
                                          "in the other join is ruled out by a directed triangle.")
                        count += 1
                        if a == b and ac == bc:
                            break
                done.append(f"({a},{b}):{count}")
                active = None
        return result("none_found", None, "No counterexample occurred in the stated range.")
    except Deadline:
        if verifying:
            return result("error", None, "The deadline interrupted independent verification of a candidate.")
        return result("none_found", None, "The time limit ended the search at the stated prefix.")
    except Exception as exc:
        return result("error", None, f"The search stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
