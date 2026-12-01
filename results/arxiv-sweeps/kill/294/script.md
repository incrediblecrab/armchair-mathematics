```python
import sys
sys.dont_write_bytecode = True

import time
START = time.monotonic()

import json
from itertools import combinations

LAST_N = 7
deadline = START + 860
pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class Deadline(Exception):
    prefix = ()


class InvalidWitness(Exception):
    pass


def poll():
    if time.monotonic() >= deadline:
        raise Deadline()


# Strict induced reading: all unlisted pairs, including the two arms, must
# be incomparable. Neither endpoint can participate, so saturation forces
# both endpoints into F. By the stated upper bound, only |F| <= n+1 can
# refute the conjecture. Bit i denotes element i+1 of [n].
#
# A query signature records rows strictly below the query in its low k
# bits, and rows strictly above it in its next k bits. A rule specifies
# the exact signature on three rows that makes them complete the query.
def extend_rules(rules, down, below, k):
    out = rules.copy()
    new = 1 << len(down)
    for j, lower_j in enumerate(down):
        bj = 1 << j
        for i in range(j):
            poll()
            bi = 1 << i
            triple = bi | bj | new
            mask = triple | (triple << k)

            # Rows are added in nondecreasing size, so these are the only
            # possible strict relations within this triple.
            ij = bool(lower_j & bi)
            ix = bool(below & bi)
            jx = bool(below & bj)
            edges = ij + ix + jx
            if edges == 0:  # Query is the bottom; choose its two arms.
                for arms in (bi | bj, bi | new, bj | new):
                    out.append((mask, arms << k))
            elif edges == 1:  # Query is an arm, above just the bottom.
                out.append((mask, bi if ij or ix else bj))
            elif edges == 2 and ij and ix:  # Query is the isolate.
                out.append((mask, 0))
    return out


def matches(signature, rules):
    for mask, required in rules:
        poll()
        if signature & mask == required:
            return True
    return False


def all_omissions_complete(rows, rules, k, top):
    for x in range(1, top):
        poll()
        if x in rows:
            continue
        signature = 0
        for i, y in enumerate(rows):
            intersection = x & y
            if intersection == y:
                signature |= 1 << i
            elif intersection == x:
                signature |= 1 << (k + i)
        if not matches(signature, rules):
            return False
    return True


def extend_bounds(rows, needs, cover, x, size, left, n, top):
    # For i in Y, consider deleting i from row Y. Unless a proper subrow
    # contains i or some row Z has Y\Z={i}, Y-i is outside F and has the
    # same relations as Y to every other row. Substitution then rules out
    # a new copy not using Y; a copy using both is impossible because no
    # comparable pair of V-hat has identical relations to its other points.
    # Future rows cannot be proper subrows and each can discharge at most
    # one remaining deletion requirement per Y. The empty row handles
    # singleton Y.
    new_need = x if size > 1 else 0
    remaining = []
    below = 0
    if size == n - 1:
        cover |= top ^ x

    for i, y in enumerate(rows):
        poll()
        dy, dx = y & ~x, x & ~y
        need = needs[i]
        if dy == 0:
            below |= 1 << i
            new_need &= ~y
        else:
            cover |= x & y  # Incomparable pair containing these elements.
            if dy & (dy - 1) == 0:
                need &= ~dy
        if dx & (dx - 1) == 0:
            new_need &= ~dx
        if pop(need) > left:
            return None
        remaining.append(need)

    # An omitted coatom [n]-i cannot be the bottom. Whether it is an arm
    # or the isolate, two incomparable family members must contain i.
    if pop(new_need) > left or (left == 0 and cover != top):
        return None
    remaining.append(new_need)
    return below, tuple(remaining), cover


def search(n, k):
    poll()
    if k < 3:
        return None  # There is an omission, and it needs three interior rows.
    top = (1 << n) - 1

    # Sort rows by (size, -mask). Among coordinate relabelings, a
    # lexicographically maximum such mask tuple has its incidence columns
    # lexicographically decreasing from high bit to low bit: swapping an
    # inverted adjacent pair increases the first differing row, even after
    # re-sorting its size group. Thus breaking column ties this way loses
    # no orbit and requires no permutation catalogue.
    def visit(rows, down, needs, cover, ties, rules):
        m = len(rows)
        left = k - m - 1
        last_size = pop(rows[-1]) if rows else 0
        try:
            for x in range(1, top):
                poll()
                size = pop(x)
                if size < last_size or (size == last_size and x >= rows[-1]):
                    continue
                if x & ~(x >> 1) & ties:
                    continue
                bounds = extend_bounds(rows, needs, cover, x, size, left, n, top)
                if bounds is None:
                    continue
                below, next_needs, next_cover = bounds
                # x is not strictly below any earlier row.
                if matches(below, rules):
                    continue
                next_rows = rows + (x,)
                next_rules = extend_rules(rules, down, below, k)
                if left == 0:
                    if all_omissions_complete(next_rows, next_rules, k, top):
                        return next_rows
                else:
                    found = visit(next_rows, down + (below,), next_needs,
                                  next_cover, ties & ~(x ^ (x >> 1)), next_rules)
                    if found is not None:
                        return found
        except Deadline as exc:
            if not exc.prefix:
                exc.prefix = rows + (x,)
            raise
        return None

    return visit((), (), (), 0, top >> 1, [])


# Independent verifier: rebuild actual sets and count *all* strict
# inclusions on four distinct points. Exactly two, with the same source,
# is precisely the specified poset. No search rules or pruning are reused.
def rebuild(mask, n):
    return frozenset(i + 1 for i in range(n) if mask & (1 << i))


def direct_copy(four):
    return sorted(sum(a < b for b in four) for a in four) == [0, 0, 0, 2]


def certificates(n, points):
    for x in range(1 << n):
        poll()
        if x in points:
            continue
        added = rebuild(x, n)
        for a, b, c in combinations(points, 3):
            poll()
            if direct_copy((added, points[a], points[b], points[c])):
                yield (x, a, b, c)
                break
        else:
            raise InvalidWitness("An omitted set has no completing triple.")


def verify(n, family):
    top = (1 << n) - 1
    if (n < 2 or len(family) > n + 1 or len(set(family)) != len(family)
            or 0 not in family or top not in family
            or any(type(x) is not int or not 0 <= x <= top for x in family)):
        raise InvalidWitness("The proposed family violates a domain or size restriction.")
    points = {x: rebuild(x, n) for x in family}
    for four in combinations(points.values(), 4):
        poll()
        if direct_copy(four):
            raise InvalidWitness("The proposed family already contains the forbidden poset.")
    for _ in certificates(n, points):
        poll()
    return points


def coverage(n, k, prefix, inclusive=False):
    parts = []
    if n > 3:
        parts.append(f"n=3..{n-1}: all |F|<=n+1")
    if k:
        parts.append(f"n={n}: all families with both endpoints and 0..{k-1} interior rows")
    op = "<=" if inclusive else "<"
    parts.append(f"n={n}, both endpoints and {k} interior rows: all row tuples "
                 f"lexicographically {op} {list(prefix)} in integer-mask order, "
                 "with rows sorted by (size,-mask) and incidence columns "
                 "nonincreasing lexicographically from high bit to low bit")
    return "; ".join(parts)


def report(status, checked, note):
    print(json.dumps(dict(status=status, checked=checked, witness=None, note=note)))


def main():
    global deadline
    for n in range(3, LAST_N + 1):
        for k in range(n):  # k interior members plus the two endpoints.
            try:
                rows = search(n, k)
            except Deadline as exc:
                report("none_found", coverage(n, k, exc.prefix),
                       "The search reached its wall-time cutoff.")
                return
            if rows is None:
                continue

            checked = coverage(n, k, rows, inclusive=True)
            family = (0,) + rows + ((1 << n) - 1,)
            deadline = START + 878
            try:
                points = verify(n, family)
            except InvalidWitness as exc:
                report("error", checked, str(exc))
                return
            except Deadline:
                report("error", checked, "Independent verification reached its cutoff.")
                return

            # Verification is complete; regenerate certificates to stream
            # the explicit output without keeping a powerset-sized table.
            deadline = START + 890
            write = sys.stdout.write
            write('{"status":"counterexample","checked":' + json.dumps(checked)
                  + ',"witness":{"n":' + str(n) + ',"family":' + json.dumps(family)
                  + ',"completions":[')
            sep = ""
            try:
                for cert in certificates(n, points):
                    poll()
                    write(sep + json.dumps(cert, separators=(",", ":")))
                    sep = ","
            except (Deadline, InvalidWitness):
                write("\n")
                report("error", checked, "The verified certificate could not be fully emitted.")
                return
            write(']},"note":"Each completion lists the omitted mask followed by '
                  'three family masks, with bit zero denoting element one."}\n')
            return

    report("none_found", f"n=3..{LAST_N} inclusive: all |F|<=n+1 up to coordinate relabeling",
           "No smaller induced-saturated family exists in the searched range.")


if __name__ == "__main__":
    main()
```
