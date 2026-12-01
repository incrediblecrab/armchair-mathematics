```python
"""
Search graphs with three hubs and an independent base. A base vertex has one
of eight neighborhoods in the hubs. Replicating the four even vs. four odd
neighborhoods gives a trade invisible after deleting any one hub: all three
two-coordinate projections agree, but the original tables need not agree.

Completeness of the rival search: every target card has high vertices of
degree >= 7 and low vertices of degree <= 3. In a rival containing a selected
triple, every vertex survives on some selected card, so its original degree
is >= 7 or <= 4. Thus its high/low status is recognizable on every matching
card. Each pair of low vertices survives together on at least one of the
three cards, so the rival's low vertices are independent too. Its number of
high vertices is 2, 3 or 4. This conclusion concerns arbitrary simple graph
rivals, not just members of the parameterized search family.

If a selected card deletes a low vertex of the rival, enumerate its at most
16 possible reattachments. Otherwise three distinct hubs were deleted. Try
all identifications of the surviving hubs, and solve the three binary-table
margins exactly. Each remaining coordinate slice is a 2x2x2 table with one
free integer. This includes identifications unrelated to those in the target.

No pair of card occurrences reconstructs: toggle the edge between their two
deleted vertices. Both occurrences survive and the total edge count changes.
Thus one unblocked triple proves r=3; blocking every triple proves r!=3,
including the possibility r=infinity.
"""

import time

START = time.monotonic()
DEADLINE = START + 740

import itertools
import json
from collections import Counter
from functools import lru_cache


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Deadline


pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


# A graph is (number of hubs, hub edge bits, tuple of base multiplicities).
# Edge ij, i<j, has bit j*(j-1)//2+i; base masks use bit i for hub i.
def edge(i, j):
    if i > j:
        i, j = j, i
    return 1 << (j * (j - 1) // 2 + i)


@lru_cache(None)
def actions(k):
    result = []
    for p in itertools.permutations(range(k)):
        tick()
        masks = [0]
        for i in p:
            masks += [m | (1 << i) for m in masks]
        edges = []
        for e in range(1 << (k * (k - 1) // 2)):
            edges.append(sum(edge(i, j) for j in range(k) for i in range(j)
                             if e & edge(p[i], p[j])))
        result.append((masks, edges))
    return result


@lru_cache(2048)
def orbit(g):
    k, e, counts = g
    return tuple(sorted({(k, edges[e], tuple(counts[i] for i in masks))
                         for masks, edges in actions(k)}))


@lru_cache(16384)
def canon(g):
    return orbit(g)[0]


def drop_bit(m, i):
    return (m & ((1 << i) - 1)) | ((m >> (i + 1)) << i)


def remove_hub(g, i):
    k, e, counts = g
    p = [a for a in range(k) if a != i]
    f = sum(edge(a, b) for b in range(k - 1) for a in range(b)
            if e & edge(p[a], p[b]))
    c = [0] * (1 << (k - 1))
    for m, number in enumerate(counts):
        c[drop_bit(m, i)] += number
    return canon((k - 1, f, tuple(c)))


@lru_cache(2048)
def deck(g):
    k, e, counts = g
    d = Counter(remove_hub(g, i) for i in range(k))
    for m, number in enumerate(counts):
        if number:
            c = list(counts)
            c[m] -= 1
            d[canon((k, e, tuple(c)))] += number
    return d


def high_degrees_ok(g):
    k, e, c = g
    for i in range(k):
        degree = sum(c[m] for m in range(1 << k) if m & (1 << i))
        degree += sum(bool(e & edge(i, j)) for j in range(k) if j != i)
        if degree < 7:
            return False
    return True


def cube_slice(cards, offset):
    # Cell b equals intercept[b] + (-1)^popcount(b) * cell[0].
    intercept = [0] * 8
    for b in range(1, 8):
        bit = b & -b
        i = bit.bit_length() - 1
        total = cards[i][2][drop_bit(offset | b, i)]
        intercept[b] = total - intercept[b ^ bit]
    for i in range(3):
        for b in range(8):
            if not (b & (1 << i)):
                total = cards[i][2][drop_bit(offset | b, i)]
                if intercept[b] + intercept[b | (1 << i)] != total:
                    return None
    lo = max(-intercept[b] for b in (0, 3, 5, 6))
    hi = min(intercept[b] for b in (1, 2, 4, 7))
    return (intercept, range(lo, hi + 1)) if lo <= hi else None


def hub_gluings(k, triple):
    # Relabel the three distinct missing hubs 0,1,2 in occurrence order.
    left = [tuple(j for j in range(k) if j != i) for i in range(3)]
    for cards in itertools.product(*(orbit(card) for card in triple)):
        tick()
        present = absent = 0
        for p, (_, f, _) in zip(left, cards):
            for j in range(len(p)):
                for i in range(j):
                    b = edge(p[i], p[j])
                    if f & edge(i, j):
                        present |= b
                    else:
                        absent |= b
        if present & absent:
            continue
        slices = [cube_slice(cards, z << 3) for z in range(1 << (k - 3))]
        if any(s is None for s in slices):
            continue
        for xs in itertools.product(*(s[1] for s in slices)):
            tick()
            counts = tuple(a - x if pop(b) % 2 else a + x
                           for (v, _), x in zip(slices, xs)
                           for b, a in enumerate(v))
            yield k, present, counts


def candidates(triple):
    for k in (2, 3, 4):
        if any(card[0] not in (k - 1, k) for card in triple):
            continue
        if sum(card[0] == k - 1 for card in triple) > k:
            continue
        low_card = next((card for card in triple if card[0] == k), None)
        if low_card is None:
            yield from hub_gluings(k, triple)
        else:
            _, e, counts = low_card
            for m in range(1 << k):
                c = list(counts)
                c[m] += 1
                yield k, e, tuple(c)


def selections(d):
    hubs = [card for card, n in d.items() if card[0] == 2 for _ in range(n)]
    if len(hubs) != 3:
        raise ValueError("wrong number of hub-deletion occurrences")
    yield tuple(hubs)
    low = next(card for card in d if card[0] == 3)
    yield hubs[0], hubs[1], low
    for triple in itertools.combinations_with_replacement(d, 3):
        tick()
        if all(d[c] >= n for c, n in Counter(triple).items()):
            yield triple


def search(g):
    g = canon(g)
    d = deck(g)
    if len(d) < 3:
        return "outside", None
    blockers = {}
    for triple in selections(d):
        tick()
        need = Counter(triple)

        def contains(hdeck):
            return all(hdeck[c] >= n for c, n in need.items())

        if any(contains(hd) for hd in blockers.values()):
            continue
        for h in candidates(triple):
            tick()
            if not high_degrees_ok(h):
                continue
            h = canon(h)
            if h != g and contains(deck(h)):
                blockers[h] = deck(h)
                break
        else:
            return "three", None
    return "hit", tuple(blockers)


# Independent verifier: build actual adjacency bitsets. Isomorphism is
# decided on the uncolored graph by trying all bijections of its degree>=5
# vertices. The remaining vertices are independent, so each bijection
# extends iff all open-neighborhood multiplicities match.
def expand(g):
    k, e, counts = g
    n = k + sum(counts)
    rows = [0] * n
    bit = 1
    for j in range(k):
        for i in range(j):
            if e & bit:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
            bit <<= 1
    v = k
    for mask, size in enumerate(counts):
        tick()
        group = ((1 << size) - 1) << v
        for i in range(k):
            if mask & (1 << i):
                rows[i] |= group
        rows[v:v + size] = [mask] * size
        v += size
    return rows


def direct_key(rows, deleted):
    alive = (1 << len(rows)) - 1
    if deleted is not None:
        alive ^= 1 << deleted
    high = []
    hist = Counter()
    for v, neighbors in enumerate(rows):
        if v % 128 == 0:
            tick()
        if v != deleted:
            r = neighbors & alive
            if pop(r) >= 5:
                high.append(v)
            else:
                hist[r] += 1
    high_mask = sum(1 << v for v in high)
    if len(high) > 4 or any(m & ~high_mask for m in hist):
        raise ValueError("direct verifier encountered an unexpected graph shape")
    best = None
    for p in itertools.permutations(high):
        e = 0
        bit = 1
        neighborhoods = [0]
        for j, v in enumerate(p):
            for u in p[:j]:
                if rows[v] & (1 << u):
                    e |= bit
                bit <<= 1
            neighborhoods += [m | (1 << v) for m in neighborhoods]
        key = (len(p), e, tuple(hist[m] for m in neighborhoods))
        if best is None or key < best:
            best = key
    return best


def direct(g, every_vertex):
    rows = expand(g)
    key = direct_key(rows, None)
    d = Counter()
    if every_vertex:
        for v in range(len(rows)):
            tick()
            d[direct_key(rows, v)] += 1
    else:
        # Equal literal open neighborhoods imply a transposition automorphism.
        groups = {}
        for v, r in enumerate(rows):
            if v % 128 == 0:
                tick()
            if r not in groups:
                groups[r] = [v, 0]
            groups[r][1] += 1
        for v, number in groups.values():
            tick()
            d[direct_key(rows, v)] += number
    return key, d


def check_small(g):
    key, d = direct(g, True)
    if key != canon(g) or d != deck(g):
        raise ValueError("compressed counts disagree with literal vertex deletions")


def verify(g, rivals):
    key, d = direct(g, False)
    order = sum(d.values())
    if order < 3 or len(d) < 3 or key != canon(g) or d != deck(g):
        raise ValueError("failed independent target check")
    rivals_decks = []
    for h in rivals:
        tick()
        other, hd = direct(h, False)
        if sum(hd.values()) != order or other == key:
            raise ValueError("invalid blocking graph")
        rivals_decks.append(hd)
    # Generate only triples of occurrences actually available, by decrementing
    # their multiplicities rather than using the search's selection routine.
    types = list(d)
    for i, a in enumerate(types):
        for j in range(i, len(types)):
            tick()
            b = types[j]
            if d[b] - int(b == a) == 0:
                continue
            for c in types[j:]:
                if d[c] - int(c == a) - int(c == b) <= 0:
                    continue
                if not any(hd[a] > 0 and hd[b] > int(b == a)
                           and hd[c] > int(c == a) + int(c == b)
                           for hd in rivals_decks):
                    raise ValueError("independent verifier found an unblocked triple")
    return len(d)


EVEN = sum(1 << m for m in (0, 3, 5, 6))
ODD = 255 ^ EVEN
POWERS = (8, 16, 32, 64, 128, 256, 512)
QS = POWERS + tuple(q for q in range(9, 64) if q not in POWERS)


def seeds():
    result = []
    for s in range(1, 256):
        tick()
        members = [m for m in range(8) if s & (1 << m)]
        if any(not any(m & (1 << j) for m in members) for j in range(3)):
            continue
        c = tuple(int(m in members) for m in range(8))
        for e in range(8):
            if canon((3, e, c)) == (3, e, c):
                result.append((s, e))
    return sorted(result, key=lambda x: (x[0] not in (EVEN, ODD), *x))


def family(q, mode, s, e):
    background = (0, 1, q - 1)[mode]
    return 3, e, tuple(q if s & (1 << m) else background for m in range(8))


def describe_graph(g):
    k, e, counts = g
    return {
        "hubs": k,
        "hub_edges": [[i, j] for j in range(k) for i in range(j)
                      if e & edge(i, j)],
        "independent_vertices_by_hub_neighbor_mask": list(counts),
    }


done = outside = 0


def coverage():
    return (
        f"First {done} completed parameter tuples, including {outside} with t<3. "
        "Outer q=8,16,32,64,128,256,512 then remaining integers 9..63 increasing; "
        "next background b=0,1,q-1 in order; innermost (S,e) ordered by "
        "(S not in {105,150},S,e) ascending. Three hubs, internal edge bits "
        "01,02,12 from least significant; independent base has q vertices of "
        "neighbor mask m if bit m of S is set, otherwise b. Use S=1..255 whose "
        "member masks have OR 7, e=0..7, retaining the lexicographically least "
        "(e,(bit_m(S) for m=0..7)) in each joint hub-permutation orbit. "
        "Rival search unrestricted by the target family."
    )


def main():
    global done, outside, DEADLINE
    ss = seeds()
    for s in (EVEN, ODD):
        check_small(family(8, 0, s, 0))
    for q in QS:
        for mode in range(3):
            for s, e in ss:
                tick()
                g = family(q, mode, s, e)
                result, rivals = search(g)
                if result == "hit":
                    DEADLINE = START + 875
                    check_small(family(8, mode, s, e))
                    t = verify(g, rivals)
                    done += 1
                    return {
                        "status": "counterexample", "checked": coverage(),
                        "witness": {"graph": describe_graph(g), "q": q,
                                    "S": s, "e": e, "b": (0, 1, q - 1)[mode],
                                    "t": t, "blocking_graphs":
                                    [describe_graph(h) for h in rivals]},
                        "note": "Every feasible triple is independently covered with multiplicity by a nonisomorphic blocking graph."
                    }
                outside += int(result == "outside")
                done += 1
    return {"status": "none_found", "checked": coverage(), "witness": None,
            "note": "Each completed in-domain graph has a triple that no nonisomorphic graph can match."}


if __name__ == "__main__":
    try:
        answer = main()
    except Deadline:
        verifying = DEADLINE > START + 740
        answer = {
            "status": "error" if verifying else "none_found",
            "checked": coverage(), "witness": None,
            "note": ("Independent witness verification timed out."
                     if verifying else
                     "The time limit stopped the search after the reported completed prefix.")
        }
    except Exception as exc:
        answer = {"status": "error", "checked": coverage(), "witness": None,
                  "note": f"Search failed with {type(exc).__name__}: {exc}."}
    print(json.dumps(answer, separators=(",", ":"), allow_nan=False))
```
