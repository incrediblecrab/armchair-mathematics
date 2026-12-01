```python
from time import monotonic

START = monotonic()
SEARCH_END = START + 865
VERIFY_END = START + 880

import json

WIDTH = 16384
CACHE = 131072
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class TimeUp(Exception):
    pass


def tick(deadline=SEARCH_END):
    if monotonic() >= deadline:
        raise TimeUp


def mask_table(images):
    # Fixed eight-bit lookup blocks, not a table over the whole state set.
    tables = []
    for start in range(0, len(images), 8):
        tick()
        t = [0] * (1 << min(8, len(images) - start))
        for x in range(1, len(t)):
            bit = x & -x
            t[x] = t[x ^ bit] | images[start + bit.bit_length() - 1]
        tables.append(t)
    return tables


def apply_table(tables, mask):
    result = 0
    for t in tables:  # At most six bytes for p <= 14.
        result |= t[mask & 255]
        mask >>= 8
    return result


def make_tables(p):
    # Strict reading: the listed ranges are inclusive, and an odd tail's
    # last state stays fixed. No states are removed as transient.
    n = 3 * p
    a = list(range(n))
    b = list(range(n))
    for j in range(1, p):
        tick()
        i = 2 * j
        a[i - 1], a[i] = i, i - 1
    a[2 * p - 1:2 * p + 2] = [2 * p, 2 * p + 1, 3]
    for j in range(p):
        tick()
        i = 2 * j
        b[i], b[i + 1] = i + 1, i
    b[2 * p] = 2
    for mapping, start in ((a, 2 * p + 2), (b, 2 * p + 1)):
        for i in range(start, n - 1, 2):
            tick()
            mapping[i], mapping[i + 1] = i + 1, i

    forward, backward = [], []
    for mapping in (a, b):
        pre = [0] * n
        for i, dest in enumerate(mapping):
            tick()
            pre[dest] |= 1 << i
        forward.append(mask_table([1 << dest for dest in mapping]))
        backward.append(mask_table(pre))
    return forward, backward


class Supersets:
    """Find a stored superset; only index a single width-bounded batch."""

    def __init__(self, words, n):
        tick()
        self.keys = sorted(words, key=popcount, reverse=True)
        self.maximum = popcount(self.keys[0]) if self.keys else -1
        self.tables = []
        size = len(self.keys)
        if size <= 32:
            return

        counts = [0] * (n + 2)
        for mask in self.keys:
            tick()
            counts[popcount(mask)] += 1
        self.limits = [0] * (n + 2)
        total = 0
        for k in range(n, -1, -1):
            total += counts[k]
            self.limits[k] = (1 << total) - 1

        # Row x indexes masks containing every requested bit of nibble x.
        for shift in range(0, n, 4):
            tick()
            rows = [bytearray((size + 7) // 8) for _ in range(16)]
            for i, mask in enumerate(self.keys):
                if not (i & 255):
                    tick()
                rows[(mask >> shift) & 15][i >> 3] |= 1 << (i & 7)
            rows = [int.from_bytes(row, "little") for row in rows]
            for bit in (1, 2, 4, 8):
                for x in range(16):
                    if not (x & bit):
                        rows[x] |= rows[x | bit]
            self.tables.append(rows)

    def find(self, need, strict=False):
        minimum = popcount(need) + int(strict)
        if minimum > self.maximum:
            return None
        if not self.tables:
            for mask in self.keys:  # At most 32 entries.
                if popcount(mask) < minimum:
                    break
                if mask & need == need:
                    return mask
            return None
        hits = self.limits[minimum]
        for rows in self.tables:  # At most eleven nibbles.
            if not need:
                break
            hits &= rows[need & 15]
            if not hits:
                return None
            need >>= 4
        return self.keys[hits.bit_length() - 1]


class Layer:
    def __init__(self, words, n):
        self.words = words
        self.index = Supersets(words, n)
        self.seen = set(words)
        self.depth = 0
        self.blocked = False


def search(p, excluded):
    n = 3 * p
    full = (1 << n) - 1
    # The supplied construction gives an upper bound T for every p >= 3.
    # Thus it suffices to exclude all lengths through T-1, inclusively.
    limit = 3 * p * p + 4 * p - 2
    excluded[p] = 0  # The empty word fixes all n distinct states.
    tables = make_tables(p)

    # Left masks are complements of prefix images; right masks are
    # preimages of individual singleton targets under suffixes.
    left = Layer({0: 0}, n)
    right = Layer({1 << i: 0 for i in range(n)}, n)
    sides = (left, right)

    # Larger masks dominate on either side. At equal depth they can
    # replace the dominated word in any reset. At smaller depth they
    # would shorten it, so a globally shortest word never needs such a
    # dominated path. A join E | B == full means image(prefix) <= B.
    while excluded[p] < limit:
        tick()
        available = [s for s in (0, 1) if not sides[s].blocked]
        if not available:
            break
        s = min(available, key=lambda j: (len(sides[j].words), sides[j].depth))
        own, other = sides[s], sides[1 - s]
        length = own.depth + other.depth + 1
        flip = 0 if s else full
        raw = {}
        for parent, path in own.words.items():
            tick()
            for letter in (0, 1):
                child = flip ^ apply_table(tables[s][letter], flip ^ parent)
                if child in raw or child in own.seen or child & parent == child:
                    continue
                if own.index.find(child, strict=True) is not None:
                    continue
                # Fixed-depth binary encoding preserves leading 'a' letters.
                code = (path | (letter << own.depth)) if s else ((path << 1) | letter)
                match = other.index.find(full ^ child)
                if match is not None:
                    if s:
                        code |= other.words[match] << (own.depth + 1)
                    else:
                        code = (code << other.depth) | other.words[match]
                    return length, code
                raw[child] = code

        excluded[p] = max(excluded[p], length)
        if excluded[p] == limit:
            return None
        if not raw:
            raise RuntimeError("shortest-word frontier exhausted despite the given upper bound")

        # raw has at most 2*WIDTH entries, even if all are incomparable.
        index = Supersets(raw, n)
        kept = {}
        for mask, path in raw.items():
            tick()
            if index.find(mask, strict=True) is None:
                kept[mask] = path
                if len(kept) > WIDTH:
                    break
        if len(kept) > WIDTH:
            own.blocked = True  # Do not commit a truncated layer.
            continue
        if len(own.seen) + len(raw) > CACHE:
            own.seen.clear()  # Forgetting only causes extra work.
        own.seen.update(raw)
        own.words = kept
        own.index = index if len(kept) == len(raw) else Supersets(kept, n)
        own.depth += 1

    # If both breadth frontiers hit the cap, stream the missing middle
    # letters by iterative deepening. Cache only proven failures.
    failed = set()

    def bridge(image, remaining, prefix):
        tick()
        key = (image, remaining)
        if key in failed:
            return None
        if not remaining:
            match = right.index.find(image)
            if match is not None:
                return (prefix << right.depth) | right.words[match]
        elif popcount(image) - remaining <= right.index.maximum:
            # Each letter has just one double fiber, so loses at most one state.
            for letter in (0, 1):
                dest = apply_table(tables[0][letter], image)
                result = bridge(dest, remaining - 1, (prefix << 1) | letter)
                if result is not None:
                    return result
        if len(failed) == CACHE:
            failed.clear()
        failed.add(key)
        return None

    for length in range(excluded[p] + 1, limit + 1):
        tick()
        middle = length - left.depth - right.depth
        for mask, prefix in left.words.items():
            tick()
            result = bridge(full ^ mask, middle, prefix)
            if result is not None:
                return length, result
        excluded[p] = length
    return None


def verify(p, word):
    # Independent scalar simulation, without search tables or subset logic.
    if type(p) is not int or p < 3 or len(word) >= 3 * p**2 + 4 * p - 1:
        raise ValueError("candidate is outside the domain or is not shorter")
    target = None
    for start in range(3 * p):
        tick(VERIFY_END)
        q = start
        for c in word:
            tick(VERIFY_END)
            if c == "a":
                if q == 0:
                    continue
                if q < 2 * p - 1:
                    q += 1 if q % 2 else -1
                    continue
                if q in (2 * p - 1, 2 * p):
                    q += 1
                    continue
                if q == 2 * p + 1:
                    q = 3
                    continue
                first = 2 * p + 2
            elif c == "b":
                if q < 2 * p:
                    q ^= 1
                    continue
                if q == 2 * p:
                    q = 2
                    continue
                first = 2 * p + 1
            else:
                raise ValueError("invalid letter")
            if (q - first) % 2:
                q -= 1
            elif q + 1 < 3 * p:
                q += 1
        if target is None:
            target = q
        elif q != target:
            raise ValueError("candidate failed independent reset verification")


def main():
    excluded = {}
    witness = None
    status = "none_found"
    note = "No shorter reset word exists in the completed ranges."
    verifying = False
    try:
        for p in range(11, 15):
            tick()
            hit = search(p, excluded)
            if hit is not None:
                verifying = True
                length, code = hit
                if not 0 <= code < (1 << length):
                    raise ValueError("invalid path encoding")
                word = format(code, "0%db" % length).replace("0", "a").replace("1", "b")
                verify(p, word)
                witness = {"p": p, "word": word}
                status = "counterexample"
                note = "Direct simulation from every state verifies a reset shorter than the conjectured minimum."
                break
    except TimeUp:
        if verifying:
            status = "error"
            note = "Independent verification did not finish within the time budget."
        else:
            note = "The time budget expired; only complete length exclusions are listed."
    except Exception as exc:
        status = "error"
        note = "Search or verification failed: " + str(exc).rstrip(".") + "."

    checked = "; ".join(
        "p=%d: no reset word of lengths 0..%d inclusive" % (p, d)
        for p, d in sorted(excluded.items())
    ) or "No completed length exclusions"
    if witness is not None:
        checked += "; p=%d: verified reset at length %d" % (witness["p"], len(witness["word"]))
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
