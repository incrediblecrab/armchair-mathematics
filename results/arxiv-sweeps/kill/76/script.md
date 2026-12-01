```python
import sys
import time

START = time.monotonic()
sys.dont_write_bytecode = True

import json
from collections import deque
from itertools import combinations
from math import comb

SEARCH_END = START + 825
VERIFY_END = START + 875
MAX_F = 36
MAX_CLAUSES = 40000
MAX_STORAGE = 450000
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class Deadline(Exception):
    pass


class StorageLimit(Exception):
    pass


def tick(end):
    if time.monotonic() >= end:
        raise Deadline


def prediction(k, ell):
    return (3 * k * ell - 5 * k + 1) // 2 - 2 * ell + 5


# Strict reading: the injection preserves the given order, the traversal starts
# at the least label, and only path edges (not nonedges) have prescribed colours.
# A positive variable means blue; variables number pairs in lexicographic order.
def solve(k, ell, n, keep_proof, end):
    pairs = list(combinations(range(n), 2))
    m = len(pairs)
    edge = [[0] * n for _ in range(n)]
    phase = [1] * (m + 1)
    for v, (a, b) in enumerate(pairs, 1):
        tick(end)
        edge[a][b] = edge[b][a] = v
        phase[v] = 1 if a // (ell - 1) == b // (ell - 1) else -1

    value = [0] * (m + 1)
    level = [0] * (m + 1)
    reason = [-1] * (m + 1)
    score = [0] * (m + 1)
    order = list(range(1, m + 1))
    trail, marks, clauses = [], [], []
    watches = [[] for _ in range(2 * m + 1)]  # Signed indices are disjoint.
    proof = [] if keep_proof else None
    head = cursor = storage = conflicts = 0

    def add(c, record):
        nonlocal storage
        storage += 4 + len(c) + (len(record) if keep_proof else 0)
        if storage > MAX_STORAGE or len(clauses) >= MAX_CLAUSES:
            raise StorageLimit
        i = len(clauses)
        clauses.append(c)
        if keep_proof:
            proof.append(record)
        if len(c) >= 2:
            watches[c[0]].append(i)
            watches[c[1]].append(i)
        return i

    def assign(lit, source):
        v = abs(lit)
        if value[v]:
            raise RuntimeError("assignment to an already assigned edge")
        value[v] = 1 if lit > 0 else -1
        level[v] = len(marks)
        reason[v] = source
        trail.append(lit)

    def truth(lit):
        return value[lit] if lit > 0 else -value[-lit]

    def propagate():
        nonlocal head
        while head < len(trail):
            tick(end)
            false_lit = -trail[head]
            head += 1
            ws = watches[false_lit]
            i = 0
            while i < len(ws):
                tick(end)
                cid = ws[i]
                c = clauses[cid]
                if c[1] != false_lit:
                    c[0], c[1] = c[1], c[0]
                first = c[0]
                if truth(first) > 0:
                    i += 1
                    continue
                for j in range(2, len(c)):
                    tick(end)
                    if truth(c[j]) >= 0:
                        c[1], c[j] = c[j], c[1]
                        watches[c[1]].append(cid)
                        ws[i] = ws[-1]
                        ws.pop()
                        break
                else:
                    if truth(first) < 0:
                        return cid
                    assign(first, cid)
                    i += 1
        return -1

    def violated_constraint():
        red = [0] * n
        for v, (a, b) in enumerate(pairs, 1):
            tick(end)
            if value[v] < 0:
                red[a] |= 1 << b

        def clique(bits, need):
            while popcount(bits) >= need:
                tick(end)
                bit = bits & -bits
                bits ^= bit
                a = bit.bit_length() - 1
                if need == 1:
                    return (a,)
                tail = clique(bits & red[a], need - 1)
                if tail is not None:
                    return (a,) + tail
            return None

        hit = clique((1 << n) - 1, k)
        if hit is not None:
            return ([edge[a][b] for a, b in combinations(hit, 2)],
                    ["K"] + [a + 1 for a in hit])

        # In increasing gap order, high[b] is the longest zigzag starting
        # at b with a smaller second vertex inside the current interval.
        # low[a] is its opposite orientation. Both updates use the old tails.
        low = [(a,) for a in range(n)]
        high = low.copy()
        for gap in range(1, n):
            tick(end)
            for a in range(n - gap):
                tick(end)
                b = a + gap
                if value[edge[a][b]] < 0:
                    continue
                left, right = (a,) + high[b], (b,) + low[a]
                if len(left) >= ell:
                    path = left[:ell]
                    return ([-edge[x][y] for x, y in zip(path, path[1:])],
                            ["P"] + sorted(x + 1 for x in path))
                if len(left) > len(low[a]):
                    low[a] = left
                if len(right) > len(high[b]):
                    high[b] = right
        return None

    def rank(lit):
        return level[abs(lit)]

    while True:
        tick(end)
        cid = propagate()
        if cid < 0:
            while cursor < m and value[order[cursor]]:
                tick(end)
                cursor += 1
            if cursor < m:
                v = order[cursor]
                cursor += 1
                marks.append(len(trail))
                assign(phase[v] * v, -1)
                continue

            bad = violated_constraint()
            if bad is None:
                red_pairs = [[a + 1, b + 1] for v, (a, b)
                             in enumerate(pairs, 1) if value[v] < 0]
                return True, red_pairs
            c, record = bad
            c.sort(key=rank, reverse=True)
            cid = add(c, record)

        # Resolve against propagation reasons until the clause is asserting,
        # or until the empty clause is derived at level zero.
        learned = set(clauses[cid])
        top = max(map(rank, learned))
        count = sum(rank(x) == top for x in learned)
        record = ["R", cid]
        p = len(trail)
        while count > (1 if top else 0):
            tick(end)
            while p:
                tick(end)
                p -= 1
                t = trail[p]
                if -t in learned and rank(t) == top:
                    break
            else:
                raise RuntimeError("conflict analysis exhausted the trail")
            src = reason[abs(t)]
            if src < 0:
                raise RuntimeError("conflict analysis reached a decision edge")
            if keep_proof:
                record.append(src)
            learned.remove(-t)
            count -= 1
            for x in clauses[src]:
                tick(end)
                if x != t and x not in learned:
                    learned.add(x)
                    count += rank(x) == top

        if not learned:
            if keep_proof:
                add([], record)
            return False, proof

        c = sorted(learned, key=rank, reverse=True)
        for x in c:
            tick(end)
            score[abs(x)] += 1
        src = add(c, record)
        jump = rank(c[1]) if len(c) > 1 else 0
        cut = marks[jump]
        while len(trail) > cut:
            tick(end)
            t = trail.pop()
            v = abs(t)
            phase[v], value[v] = value[v], 0
        del marks[jump:]
        head = min(head, cut)
        assign(c[0], src)
        cursor = 0
        conflicts += 1
        if conflicts % 16 == 0:
            order.sort(key=score.__getitem__, reverse=True)
        if conflicts % 256 == 0:
            for v in order:
                tick(end)
                score[v] //= 2


def compact(rows, end):
    live = {len(rows) - 1}
    for i in range(len(rows) - 1, -1, -1):
        tick(end)
        if i in live and rows[i][0] == "R":
            live.update(rows[i][1:])
    ids, out = {}, []
    for i in sorted(live):
        tick(end)
        row = rows[i]
        ids[i] = len(out)
        out.append(["R"] + [ids[p] for p in row[1:]] if row[0] == "R" else row)
    return out


def verify_colouring(w, end):
    # Independent direct enumeration, pruning a partial injection only when
    # a required edge is wrong or too few labels remain.
    n, k, ell = w["n"], w["k"], w["ell"]
    if k < 2 or ell < 3 or n != prediction(k, ell):
        return False
    red = set()
    for a, b in w["red_pairs"]:
        tick(end)
        if not 1 <= a < b <= n or (a, b) in red:
            return False
        red.add((a, b))

    def red_copy(chosen, start, need):
        if not need:
            return True
        for x in range(start, n - need + 2):
            tick(end)
            if all((y, x) in red for y in chosen):
                if red_copy(chosen + (x,), x + 1, need - 1):
                    return True
        return False

    def blue_copy(lo, hi, prev, need, take_low):
        if not need:
            return True
        choices = range(lo, hi - need + 2) if take_low else range(lo + need - 1, hi + 1)
        for x in choices:
            tick(end)
            if prev and (min(prev, x), max(prev, x)) in red:
                continue
            if take_low:
                found = blue_copy(x + 1, hi, x, need - 1, False)
            else:
                found = blue_copy(lo, x - 1, x, need - 1, True)
            if found:
                return True
        return False

    return not red_copy((), 1, k) and not blue_copy(1, n, 0, ell, True)


def verify_refutation(w, end):
    # K/P rows name increasing vertex subsets, not solver clauses. Rebuild
    # their clauses from the definition. R rows give zero-based parent rows:
    # start with the first and resolve with each remaining parent in order.
    n, k, ell = w["n"], w["k"], w["ell"]
    if k < 2 or ell < 3 or n != prediction(k, ell) - 1:
        return False

    def number(a, b):
        if b < a:
            a, b = b, a
        return (a - 1) * (2 * n - a) // 2 + b - a

    checked = []
    terms = 0
    for row in w["proof"]:
        tick(end)
        tag, args = row[0], row[1:]
        if tag in ("K", "P"):
            if len(args) != (k if tag == "K" else ell):
                return False
            if args != sorted(set(args)) or args[0] < 1 or args[-1] > n:
                return False
            if tag == "K":
                c = {number(a, b) for a, b in combinations(args, 2)}
            else:
                labels = deque(args)
                prev = labels.popleft()
                c = set()
                take_high = True
                while labels:
                    tick(end)
                    x = labels.pop() if take_high else labels.popleft()
                    c.add(-number(prev, x))
                    prev, take_high = x, not take_high
        elif tag == "R":
            if not args or any(not 0 <= i < len(checked) for i in args):
                return False
            c = set(checked[args[0]])
            for i in args[1:]:
                tick(end)
                rhs = checked[i]
                pivot = None
                for x in rhs:
                    tick(end)
                    if -x in c:
                        if pivot is not None:
                            return False
                        pivot = x
                if pivot is None:
                    return False
                c.remove(-pivot)
                c.update(rhs)
                c.remove(pivot)
        else:
            return False
        terms += len(c)
        if terms > MAX_STORAGE:
            return False
        checked.append(c)
    return bool(checked) and not checked[-1]


def search(table):
    # No checked rectangle is stated for this formula. F <= 36 includes all
    # suggested cases and additional nontrivial ones on both axes; novelty
    # relative to an unspecified computation cannot be certified.
    jobs = []
    for k in range(2, (MAX_F + 1) // 2 + 1):
        for ell in range(3, MAX_F + 1):
            f = prediction(k, ell)
            if f > MAX_F:
                continue
            table[k, ell] = ["-", "-"]
            for slot in (0, 1):
                n = f - 1 + slot
                jobs.append((k != 2 and ell != 3, n, comb(n, k) + comb(n, ell),
                             k, ell, slot))
    jobs.sort()

    # Increasing time slices avoid spending the entire run on one hard case.
    # Only decided outcomes or fixed storage-cap hits are skipped on retry.
    for seconds in (0.25, 1, 4, 16, 64, 256, 825):
        for nontrivial, n, _, k, ell, slot in jobs:
            now = time.monotonic()
            if now >= SEARCH_END:
                return None
            state = table[k, ell]
            if state[slot] not in ("-", "?"):
                continue
            if not nontrivial:
                # k=2 forces every edge blue. For ell=3, avoidance of the
                # blue path means at most one earlier blue neighbour per
                # vertex. Greedy 2-colouring of this blue graph gives a red
                # clique of size ceil(n/2); disjoint blue pairs attain it.
                sat = n < (ell if k == 2 else 2 * k - 1)
                if sat == (slot == 0):
                    state[slot] = "S" if sat else "U"
                    continue

            state[slot] = "?"
            try:
                sat, data = solve(k, ell, n, slot == 0, min(SEARCH_END, now + seconds))
            except Deadline:
                continue
            except StorageLimit:
                state[slot] = "C"
                continue

            if sat != (slot == 0):
                state[slot] = "V"
                w = {"k": k, "ell": ell, "n": n, "F": prediction(k, ell)}
                if sat:
                    w.update(kind="avoiding_colouring", red_pairs=data,
                             other_pairs="blue")
                    valid = verify_colouring(w, VERIFY_END)
                else:
                    w.update(kind="resolution_refutation", proof=compact(data, VERIFY_END))
                    valid = verify_refutation(w, VERIFY_END)
                if not valid:
                    raise RuntimeError("candidate failed independent verification")
                state[slot] = "S" if sat else "U"
                return w
            state[slot] = "S" if sat else "U"
    return None


def main():
    table, witness = {}, None
    try:
        witness = search(table)
        if witness is None:
            status = "none_found"
            note = "No verified refutation was found in the reported search."
        else:
            status = "counterexample"
            if witness["kind"] == "avoiding_colouring":
                note = "The verified colouring avoids both objects at the predicted threshold."
            else:
                note = "The verified proof rules out every avoiding colouring one vertex below the predicted threshold."
    except Deadline:
        status = "error"
        note = "Independent certification did not finish before its deadline."
    except Exception as exc:
        status = "error"
        note = "Search failed with {}: {}.".format(type(exc).__name__, exc)

    checked = ("Entries k,ell:xy give avoidance at F-1 (x) and F (y); "
               "S=SAT, U=UNSAT, ?=slice expired, C=storage cap, "
               "V=uncertified candidate, -=not attempted; " +
               "; ".join("{},{}:{}".format(k, ell, "".join(table[k, ell]))
                         for k, ell in sorted(table)))
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
