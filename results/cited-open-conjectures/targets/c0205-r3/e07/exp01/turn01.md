```python
from collections import Counter
from itertools import combinations
import json
import random
import tempfile

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def flood(rows, live, root, goal=0):
    seen = todo = 1 << root
    while todo and seen != live and not (seen & goal):
        b = todo & -todo
        new = rows[b.bit_length() - 1] & live & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def transpose(rows):
    rev = [0] * len(rows)
    for u, row in enumerate(rows):
        for v in bits(row):
            rev[v] |= 1 << u
    return rev

def check_strong3(rows):
    n = len(rows)
    full = (1 << n) - 1
    rev = transpose(rows)
    count = 0
    for size in range(3):
        for deleted in combinations(range(n), size):
            live = full ^ sum(1 << x for x in deleted)
            root = (live & -live).bit_length() - 1
            assert flood(rows, live, root) == live
            assert flood(rev, live, root) == live
            count += 1
    return count

def separator_after_removal(rows, rev, u, v, pairs, full):
    # Before removing u->v the graph was strongly 3-connected. A failure
    # is therefore equivalent to losing reachability from u to v.
    if rows[u].bit_count() <= 2:
        return rows[u]
    if rev[v].bit_count() <= 2:
        return rev[v]
    common = rows[u] & rev[v]
    c = common.bit_count()
    if c >= 3:
        return None
    # A separator must contain every common intermediate. Any separator
    # of size <2 can be padded to size 2 without deleting u or v.
    if c == 2:
        choices = (common,)
    elif c == 1:
        extra = full & ~(common | (1 << u) | (1 << v))
        choices = (common | (1 << x) for x in bits(extra))
    else:
        choices = pairs[u, v]
    for s in choices:
        if not (flood(rows, full ^ s, u, 1 << v) & (1 << v)):
            return s
    return None

def sole_crossing(rows, u, v, s):
    full = (1 << len(rows)) - 1
    assert s.bit_count() <= 2 and not (s & ((1 << u) | (1 << v)))
    assert rows[u] & (1 << v)
    without = rows.copy()
    without[u] ^= 1 << v
    live = full ^ s
    shore = flood(without, live, u)
    other = live ^ shore
    assert other & (1 << v)
    assert [(x, rows[x] & other) for x in bits(shore) if rows[x] & other] == [(u, 1 << v)]
    return [u, v, s, shore]

def run_size(b):
    n = b + 3
    full = (1 << n) - 1
    arcs = [(u, v) for u in range(n) for v in range(n)
            if u != v and (u >= 3 or v >= 3)]
    pairs = {(u, v): tuple((1 << x) | (1 << y) for x, y in
                          combinations((z for z in range(n) if z != u and z != v), 2))
             for u, v in arcs}
    hist = {"contacts-first": Counter(), "unrestricted": Counter()}
    best = None
    for seed in range(128):
        order = arcs.copy()
        random.Random(seed).shuffle(order)
        mode = "unrestricted" if seed % 2 else "contacts-first"
        if mode == "contacts-first":
            order.sort(key=lambda e: min(e) >= 3)
        rows = [full ^ (1 << u) for u in range(n)]
        rev = rows.copy()
        kept = {}
        for u, v in order:
            rows[u] ^= 1 << v
            rev[v] ^= 1 << u
            s = separator_after_removal(rows, rev, u, v, pairs, full)
            if s is not None:
                rows[u] |= 1 << v
                rev[v] |= 1 << u
                kept[u, v] = s

        assert transpose(rows) == rev
        checks = check_strong3(rows)
        surviving = {(u, v) for u in range(n) for v in bits(rows[u]) if max(u, v) >= 3}
        assert surviving == set(kept)
        cuts = [sole_crossing(rows, u, v, kept[u, v]) for u, v in sorted(surviving)]
        degrees = [(rev[x].bit_count(), rows[x].bit_count()) for x in range(3, n)]
        score = degrees.count((3, 3))
        hist[mode][score] += 1
        if best is None or score < best["score"]:
            best = dict(b=b, seed=seed, mode=mode, score=score, rows=rows,
                        interior_in_out=degrees, deletion_checks=checks, cuts=cuts)

    print("INTERIOR", b, "score:frequency",
          {mode: dict(sorted(h.items())) for mode, h in hist.items()})
    print("BEST", {k: v for k, v in best.items() if k != "cuts"},
          "certified_nonclique_arcs", len(best["cuts"]), flush=True)
    return best

def check_four_copies(best):
    b = best["b"]
    n = 3 + 4*b
    rows = [0] * n
    mappings = [[x if x < 3 else x + i*b for x in range(3+b)] for i in range(4)]
    for p in mappings:
        for u, row in enumerate(best["rows"]):
            for v in bits(row):
                if max(u, v) >= 3:
                    rows[p[u]] |= 1 << p[v]
    deletion_checks = check_strong3(rows)
    cuts = []
    for p in mappings:
        for u, v, s, _ in best["cuts"]:
            gs = sum(1 << p[x] for x in bits(s))
            cuts.append(sole_crossing(rows, p[u], p[v], gs))
    assert len({(u, v) for u, v, _, _ in cuts}) == len(cuts) == sum(r.bit_count() for r in rows)
    rev = transpose(rows)
    degrees = [(rev[x].bit_count(), rows[x].bit_count()) for x in range(n)]
    assert all(min(d) >= 4 for d in degrees[:3])
    both = [x for x, d in enumerate(degrees) if d == (3, 3)]
    assert len(both) == 4 * best["score"]
    print("FOUR-COPY", dict(b=b, n=n, arcs=len(cuts), deletion_checks=deletion_checks,
                            sole_crossing_cuts=len(cuts), terminal_in_out=degrees[:3],
                            vertices_33=both), flush=True)
    return dict(rows=rows, cuts=cuts, deletion_checks=deletion_checks)

bests = [run_size(b) for b in (10, 12, 14)]
winner = min(bests, key=lambda a: (a["score"], a["b"], a["seed"]))
glued = check_four_copies(winner)
with tempfile.NamedTemporaryFile(mode="w", prefix="terminal-gadgets-", suffix=".json",
                                 dir=".", delete=False) as f:
    json.dump(dict(terminals=[0, 1, 2], row_encoding="bit v denotes head v",
                   cut_encoding=["tail", "head", "deleted_mask", "tail_shore_mask"],
                   best_by_size=bests, glued_best=glued), f)
    print("ARTIFACT", f.name)
```
