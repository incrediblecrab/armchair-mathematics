```python
import time

START = time.monotonic()
SEARCH_END = START + 865
VERIFY_END = START + 885

import heapq
import json
from functools import lru_cache

MAX_N = 12  # Parent size; includes a nontrivial deletion test at k=5.
KS = (3, 4, 5)
POP = tuple(bin(i).count("1") for i in range(1 << MAX_N))


class Deadline(Exception):
    pass


class Retry(Exception):
    pass


def poll(end=SEARCH_END):
    if time.monotonic() >= end:
        raise Deadline


# ways[m][t] counts permutations of size m with exactly t inversions.
ways = [[1]]
for m in range(1, MAX_N):
    row = [0] * (1 + m * (m - 1) // 2)
    for t, count in enumerate(ways[-1]):
        for j in range(m):
            row[t + j] += count
    ways.append(row)

done = {}


def layer(m, t, skip):
    """Lexicographic enumeration, skipping whole already-settled subtrees."""
    def visit(items, left, prefix):
        nonlocal skip
        r = len(items)
        if not r:
            yield prefix
            return
        prev = ways[r - 1]
        for j in range(max(0, left - len(prev) + 1), min(r - 1, left) + 1):
            size = prev[left - j]
            if skip >= size:
                skip -= size
            else:
                yield from visit(items[:j] + items[j + 1:], left - j,
                                 prefix + (items[j],))

    yield from visit(tuple(range(m)), t, ())


def inverse(v):
    a = [0] * len(v)
    for i, x in enumerate(v):
        a[x] = i
    return tuple(a)


def rc(v):
    return tuple(len(v) - 1 - x for x in reversed(v))


def orders(m):
    yield tuple(range(0, m - 1, 2)) + tuple(range(1, m - 1, 2))
    for mask in range(1 << (m - 2)):
        left, right = [], [0]
        for i in range(1, m - 1):
            (left if mask & (1 << (i - 1)) else right).append(i)
        yield tuple(left[::-1] + right)


@lru_cache(None)
def networks(m, k):
    # Positive certificates: repeat an ordering of the generators k times,
    # swapping only descents. Simulate all binary inputs in parallel. A 1
    # denotes a small entry, so a comparator sends OR left and AND right.
    size = 1 << m
    all_bits = (1 << size) - 1
    wires = [sum(1 << b for b in range(size) if b & (1 << i))
             for i in range(m)]
    allowed = [0] * size
    words, seen = [], set()
    for order in orders(m):
        poll()
        word = order * k
        a = wires.copy()
        for i in word:
            x, y = a[i], a[i + 1]
            a[i], a[i + 1] = x | y, x & y
        bad = 0
        for x, y in zip(a, a[1:]):
            bad |= y & ~x
        good = all_bits ^ bad
        if good == all_bits:
            return [word], None
        if good in seen:
            continue
        seen.add(good)
        flag = 1 << len(words)
        words.append(word)
        raw = good.to_bytes((size + 7) // 8, "little")
        for b in range(size):
            if raw[b >> 3] & (1 << (b & 7)):
                allowed[b] |= flag
    return words, allowed


def sorting_network(iv, k):
    words, allowed = networks(len(iv), k)
    if allowed is None:
        return words[0]
    # Thresholding commutes with compare-exchange. A single common network
    # sorting every value threshold sorts the actual permutation.
    live = (1 << len(words)) - 1
    mask = 0
    for pos in iv[:-1]:
        mask |= 1 << pos
        live &= allowed[mask]
        if not live:
            return None
    return words[(live & -live).bit_length() - 1]


def slack(v, k):
    # Each misplaced prefix entry must cross this cut at least once.
    prefix = packed = 0
    for j, x in enumerate(v[:-1]):
        prefix |= 1 << x
        free = k - POP[prefix >> (j + 1)]
        if free < 0:
            return None
        packed |= free << (3 * j)
    return packed


dead = set()


def exact_word(v, initial, limit):
    """Undo descents; return an identity-to-v word, or None after exhaustion."""
    identity = tuple(range(len(v)))
    path = []
    calls = 0

    def visit(a, s):
        nonlocal calls
        calls += 1
        if calls % 256 == 0:
            poll()
        if calls > limit:
            raise Retry
        if a == identity:
            return True
        key = (a, s)
        if key in dead:
            return False
        moves = []
        for i, (x, y) in enumerate(zip(a, a[1:])):
            if x <= y:
                continue
            free = (s >> (3 * i)) & 7
            # A productive swap spends one use but also removes one required
            # crossing. Every other swap must spend one unit of slack.
            productive = y <= i < x
            if productive or free:
                ns = s if productive else s - (1 << (3 * i))
                moves.append((not productive, -free, i, ns))
        for _, _, i, ns in sorted(moves):
            b = a[:i] + (a[i + 1], a[i]) + a[i + 2:]
            path.append(i)
            if visit(b, ns):
                return True
            path.pop()
        # The permutation and slack determine all remaining capacities.
        # Eviction costs work but cannot change a decision.
        if len(dead) >= 90000:
            dead.clear()
        dead.add(key)
        return False

    return tuple(reversed(path)) if visit(v, initial) else None


def extensions(v, iv, t, k):
    # For a fixed bad child, choose a weak parent of minimum inversion count,
    # if one exists. Its inserted point cannot be in an inversion with a
    # position-neighbor or a value-neighbor: swapping that pair preserves the
    # deletion pattern and reduces length by one. It also preserves weakness:
    # omit the pair's unique crossing in a witnessing word, which exchanges
    # their final labels and leaves a word of the new inversion length.
    m = len(v)
    prefix = 0
    for p in range(1, m):
        prefix |= 1 << v[p - 1]
        for x in range(v[p - 1] + 1, v[p] + 1):
            if iv[x - 1] >= p or iv[x] < p:
                continue
            extra = p + x - 2 * POP[prefix & ((1 << x) - 1)]
            # With zero extra inversions the point never moves in a reduced
            # word; removing its idle wire preserves the generator bound.
            # The only minimal insertions at an endpoint also have extra=0.
            if not extra or t + extra > k * m:
                continue
            a = tuple(y + (y >= x) for y in v)
            w = a[:p] + (x,) + a[p:]
            s = slack(w, k)
            if s is not None:
                yield w, p, s


def examine(v, t, k, limit):
    # Inversion and reverse-complement preserve both bounded-word existence
    # and point deletion. The least orbit member comes first in this layer.
    iv = inverse(v)
    if min(iv, rc(v), rc(iv)) < v:
        return None
    if sorting_network(iv, k) is not None:
        return None
    parents = list(extensions(v, iv, t, k))
    if not parents:
        return None
    s = slack(v, k)
    if s is not None and t <= k * (len(v) - 1):
        if exact_word(v, s, limit) is not None:
            return None
    for w, p, s in parents:
        net = sorting_network(inverse(w), k)
        if net is None:
            word = exact_word(w, s, limit)
        else:
            a = list(w)
            steps = []
            for j in net:
                if a[j] > a[j + 1]:
                    a[j], a[j + 1] = a[j + 1], a[j]
                    steps.append(j)
            word = steps[::-1]
        if word is not None:
            return {
                "k": k, "w": [x + 1 for x in w],
                "reduced_word": [i + 1 for i in word],
                "delete_position": p + 1,
                "deleted_pattern": [x + 1 for x in v],
            }
    return None


def verify(candidate):
    # Independent verifier: replay the positive witness, re-rank the actual
    # deletion, then search FORWARD with explicit use counts and no search
    # cache, symmetry reduction, or network certificates from the main solver.
    w = candidate["w"]
    k = candidate["k"]
    p = candidate["delete_position"]
    word = candidate["reduced_word"]
    n = len(w)
    a = list(range(1, n + 1))
    if sorted(w) != a or not 1 <= p <= n or k < 1:
        return False
    if len(word) != sum(x > y for i, x in enumerate(w) for y in w[i + 1:]):
        return False
    counts = [0] * (n - 1)
    for j in word:
        if not 1 <= j < n:
            return False
        counts[j - 1] += 1
        a[j - 1], a[j] = a[j], a[j - 1]
    if a != w or any(c > k for c in counts):
        return False
    raw = w[:p - 1] + w[p:]
    target = tuple(1 + sum(y < x for y in raw) for x in raw)
    if list(target) != candidate["deleted_pattern"]:
        return False
    m = len(target)
    dest = {x: j for j, x in enumerate(target)}
    length = sum(x > y for i, x in enumerate(target) for y in target[i + 1:])
    if length > k * (m - 1):
        return True

    @lru_cache(65536)
    def reachable(state, used):
        poll(VERIFY_END)
        if state == target:
            return True
        prefix = 0
        for j, x in enumerate(state[:-1]):
            prefix |= 1 << dest[x]
            if used[j] + bin(prefix >> (j + 1)).count("1") > k:
                return False
        for j in range(m - 1):
            x, y = state[j:j + 2]
            # Every crossing in a reduced word creates a final inversion.
            if x < y and dest[x] > dest[y] and used[j] < k:
                b = state[:j] + (y, x) + state[j + 2:]
                c = used[:j] + (used[j] + 1,) + used[j + 1:]
                if reachable(b, c):
                    return True
        return False

    try:
        return not reachable(tuple(range(1, m + 1)), (0,) * (m - 1))
    finally:
        reachable.cache_clear()


def search():
    queue = []
    for k in KS:
        for m in range(MAX_N):
            universal = m < 2 or networks(m, k)[1] is None
            for t, count in enumerate(ways[m]):
                key = (k, m, t)
                # No adjacent equal letters in a reduced word, so length
                # at most 2k implies at most k occurrences of each letter.
                if universal or t <= 2 * k or t > k * m:
                    done[key] = count
                else:
                    done[key] = 0
                    heapq.heappush(queue, (count * m * m, key, 4096))
    while queue:
        poll()
        cost, key, limit = heapq.heappop(queue)
        k, m, t = key
        try:
            for v in layer(m, t, done[key]):
                poll()
                candidate = examine(v, t, k, limit)
                if candidate is not None:
                    return candidate
                done[key] += 1
        except Retry:
            # An unfinished child is not counted. Revisit it with more work
            # after cheaper layers, rather than letting one hard DFS dominate.
            heapq.heappush(queue, (cost + 4 * limit, key, 4 * limit))
    return None


def ranges(values):
    out = []
    i = 0
    while i < len(values):
        j = i
        while j + 1 < len(values) and values[j + 1] == values[j] + 1:
            j += 1
        out.append(str(values[i]) if i == j else f"{values[i]}-{values[j]}")
        i = j + 1
    return ",".join(out) or "-"


def coverage():
    rows = []
    for k in KS:
        for m in range(MAX_N):
            full, partial = [], []
            for t, total in enumerate(ways[m]):
                q = done.get((k, m, t), 0)
                if q == total:
                    full.append(t)
                elif q:
                    partial.append(f"{t}:{q}/{total}")
            if full or partial:
                row = f"({k},{m + 1}) full={ranges(full)}"
                if partial:
                    row += " partial=" + ",".join(partial)
                rows.append(row)
    return ("All one-point extensions of the listed children are ruled out "
            "as counterexamples; keys are (k,parent size), full gives inclusive "
            "child inversion counts, and partial t:q/T means the first q of T "
            "children with t inversions in lexicographic order: "
            + ("; ".join(rows) or "none"))


def main():
    status, witness, candidate = "none_found", None, None
    try:
        candidate = search()
        if candidate is None:
            note = "No counterexample exists in the completed finite range."
        elif verify(candidate):
            status, witness = "counterexample", candidate
            note = "The reduced word and failing deletion were independently verified, with all witness indices one-based."
        else:
            status = "error"
            note = "Independent verification rejected the search candidate."
    except Deadline:
        if candidate is None:
            note = "The wall-time cutoff stopped the search after the stated coverage."
        else:
            status = "error"
            note = "Independent verification did not finish before the cutoff, so no witness is reported."
    except Exception as exc:
        status = "error"
        note = f"The search failed with {type(exc).__name__}: {exc}."
    print(json.dumps({"status": status, "checked": coverage(),
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
