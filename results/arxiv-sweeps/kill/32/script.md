```python
import sys
import time

START = time.monotonic()
sys.dont_write_bytecode = True

import json
from collections import Counter, defaultdict
from itertools import combinations, product

# Exhaust orders in increasing order, including one beyond the suggested 3..8.
MAX_N = 9
deadline = START + 870
POP = tuple(bin(x).count("1") for x in range(1 << MAX_N))


class BudgetExpired(Exception):
    pass


class Found(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise BudgetExpired()


def extend(g, mask):
    bit = 1 << len(g)
    return tuple(row | (bit if mask & (1 << i) else 0)
                 for i, row in enumerate(g)) + (mask,)


def drop(g, v):
    low = (1 << v) - 1
    return tuple((row & low) | ((row >> (v + 1)) << v)
                 for i, row in enumerate(g) if i != v)


def isomorphism(a, b):
    """Return a vertex map a -> b, or None, using exact domain restriction."""
    if a == b:
        return tuple(range(len(a)))
    by_degree = defaultdict(int)
    for j, row in enumerate(b):
        by_degree[POP[row]] |= 1 << j
    domains = [by_degree[POP[row]] for row in a]
    image = [-1] * len(a)

    def visit(left, dom):
        tick()
        if not left:
            return True
        i = min(left, key=lambda u: POP[dom[u]])
        rest = tuple(u for u in left if u != i)
        choices = dom[i]
        while choices:
            bit = choices & -choices
            choices ^= bit
            j = bit.bit_length() - 1
            nxt = dom.copy()
            for u in rest:
                allowed = b[j] if a[i] & (1 << u) else ~(b[j] | bit)
                nxt[u] &= allowed
                if not nxt[u]:
                    break
            else:
                image[i] = j
                if visit(rest, nxt):
                    return True
        return False

    return tuple(image) if visit(tuple(range(len(a))), domains) else None


def card_columns(parent, parent_cards, smaller, old_extensions):
    # Column v gives the type after attaching mask and deleting old vertex v.
    columns = []
    for v, card_id in enumerate(parent_cards):
        tick()
        perm = isomorphism(drop(parent, v), smaller[card_id])
        if perm is None:
            raise RuntimeError("parent card disagrees with its stored type")
        translated = [0]
        for i in range(len(parent)):
            bit = 0 if i == v else 1 << perm[i - (i > v)]
            translated += [x | bit for x in translated]
        lookup = old_extensions[card_id]
        columns.append([lookup[x] for x in translated])
    return columns


def edge_list(g):
    return [[u, v] for v, row in enumerate(g)
            for u in range(v) if row & (1 << u)]


def propose_witness(owner, graphs, decks, extensions):
    deck = decks[owner]
    rows = {h: tuple(dict.fromkeys(extensions[h])) for h in deck}
    witness = {"n": len(deck), "edges": edge_list(graphs[owner]),
               "rival_edges": [], "triples": []}
    rival_indices = {}
    for triple in combinations(range(len(deck)), 3):
        tick()
        need = Counter(deck[v] for v in triple)
        anchor = min(need, key=lambda h: len(rows[h]))
        for other in rows[anchor]:
            if other != owner and all(decks[other].count(h) >= count
                                      for h, count in need.items()):
                if other not in rival_indices:
                    rival_indices[other] = len(witness["rival_edges"])
                    witness["rival_edges"].append(edge_list(graphs[other]))
                witness["triples"].append({
                    "deleted": list(triple), "rival_index": rival_indices[other]
                })
                break
        else:
            raise RuntimeError("could not recover a rival for a triple")
    return witness


def verify(w):
    # Independent verifier: rebuild Boolean matrices from the output edges.
    # It uses neither the extension tables nor the search's isomorphism code.
    n = w["n"]

    def matrix(edges):
        a = [[False] * n for _ in range(n)]
        for i, j in edges:
            if not (0 <= i < j < n) or a[i][j]:
                raise ValueError("invalid witness edge list")
            a[i][j] = a[j][i] = True
        return a

    def cards(a):
        return [[[value for j, value in enumerate(row) if j != v]
                 for i, row in enumerate(a) if i != v] for v in range(len(a))]

    def same(a, b):
        tick()
        da, db = list(map(sum, a)), list(map(sum, b))
        if sorted(da) != sorted(db):
            return False
        order = sorted(range(len(a)), key=lambda u: da.count(da[u]))
        choices = [[j for j in range(len(b)) if db[j] == da[u]] for u in order]

        def match(assigned):
            tick()
            k = len(assigned)
            if k == len(order):
                return True
            u = order[k]
            for j in choices[k]:
                if j not in assigned and all(
                    a[u][order[l]] == b[j][p] for l, p in enumerate(assigned)
                ) and match(assigned + (j,)):
                    return True
            return False

        return match(())

    g = matrix(w["edges"])
    types, labels = [], []
    for card in cards(g):
        for i, rep in enumerate(types):
            if same(card, rep):
                labels.append(i)
                break
        else:
            labels.append(len(types))
            types.append(card)
    if n < 3 or len(types) < 3:
        raise ValueError("witness does not meet the hypothesis")

    matches = []
    for edges in w["rival_edges"]:
        rival = matrix(edges)
        if same(g, rival):
            raise ValueError("alleged rival is isomorphic to the witness")
        rc = cards(rival)
        matches.append([[j for j, card in enumerate(rc) if same(rep, card)]
                        for rep in types])

    triples = list(combinations(range(n), 3))
    if len(w["triples"]) != len(triples):
        raise ValueError("wrong number of triple certificates")
    for triple, proof in zip(triples, w["triples"]):
        index = proof["rival_index"]
        if tuple(proof["deleted"]) != triple or not 0 <= index < len(matches):
            raise ValueError("invalid triple certificate")
        options = [matches[index][labels[v]] for v in triple]
        for target in product(*options):
            if len(set(target)) == 3:
                proof["rival_deleted"] = list(target)
                break
        else:
            raise ValueError("rival lacks three matching card occurrences")


def grow(n, parents, parent_decks, smaller, old_extensions, progress):
    global deadline
    graphs, decks, extensions = [], [], []
    buckets = {}
    settled = bytearray()
    progress.update(n=n, total=len(parents), rows=0, finalized=0)

    for h, parent in enumerate(parents):
        tick()
        columns = card_columns(parent, parent_decks[h], smaller, old_extensions)
        row, members = [], {}
        for mask in range(1 << len(parent)):
            if mask % 16 == 0:
                tick()
            deck = tuple(col[mask] for col in columns) + (h,)
            key = tuple(sorted(deck))
            pool = buckets.get(key)
            if pool is None:
                if key[0] != h:
                    raise RuntimeError("missing graph in an earlier parent row")
                pool = buckets[key] = []

            # Every owner of this full deck occurs in its least-card row.
            # Only reuse a singleton bucket without an isomorphism test AFTER
            # that row is complete; full-deck reconstructibility is not assumed.
            if h != key[0] and len(pool) == 1:
                owner = pool[0]
            else:
                g = extend(parent, mask)
                for owner in pool:
                    if isomorphism(g, graphs[owner]) is not None:
                        break
                else:
                    if h != key[0]:
                        raise RuntimeError("inconsistent full-deck bucket")
                    owner = len(graphs)
                    pool.append(owner)
                    graphs.append(g)
                    decks.append(deck)
                    settled.append(len(set(key)) < 3)
            row.append(owner)
            members[owner] = key
        extensions.append(row)

        # This row contains EVERY possible rival having card h. Remove one
        # occurrence of h from each deck, then index the remaining singletons
        # and doubles by bitsets of nonisomorphic owners.
        once, twice = defaultdict(int), defaultdict(int)
        pending = []
        for local, (owner, key) in enumerate(members.items()):
            bit = 1 << local
            rest = list(key)
            rest.remove(h)
            for i, x in enumerate(rest):
                if i and rest[i - 1] == x:
                    twice[x] |= bit
                else:
                    once[x] |= bit
            if not settled[owner]:
                pending.append((owner, bit, rest))

        for owner, bit, rest in pending:
            tick()
            for x, y in combinations(rest, 2):
                owners = twice[x] if x == y else once[x] & once[y]
                if owners == bit:
                    settled[owner] = 1
                    break

        finished = 0
        for owner, key in members.items():
            if key[-1] == h:
                # All card rows for this graph have now been examined.
                if not settled[owner]:
                    progress["verifying"] = True
                    deadline = START + 890
                    witness = propose_witness(owner, graphs, decks, extensions)
                    verify(witness)
                    raise Found(witness)
                finished += 1
        progress["finalized"] += finished
        progress["rows"] = h + 1

    if progress["finalized"] != len(graphs):
        raise RuntimeError("finalized count disagrees with enumeration")
    if n >= 3:
        progress["full"].append((n, len(graphs)))
    progress["n"] = None
    return graphs, decks, extensions


def checked(p, witness):
    full = ", ".join("%d:%d" % entry for entry in p["full"]) or "none"
    text = "Complete orders, n:number of unlabeled graphs = " + full
    if p["n"] is not None and p["n"] >= 3:
        text += ("; n={n}: all graphs with maximum card ID < {rows} "
                 "({finalized} graphs finalized, {rows}/{total} whole parent "
                 "rows); IDs start at 0 at each order, in first-discovery order "
                 "by (parent ID, increasing neighborhood mask), starting with "
                 "K1 and appending the new vertex last, bit i for vertex i"
                 ).format(**p)
    if witness is not None:
        text += "; also the displayed witness in the next row"
    return text


def main():
    p = {"full": [], "n": None, "verifying": False}
    witness = None
    try:
        # The empty graph extended by mask 0 gives the unique one-vertex graph.
        smaller, parents, parent_decks, extensions = [()], [(0,)], [(0,)], [[0]]
        for n in range(2, MAX_N + 1):
            new, new_decks, new_extensions = grow(
                n, parents, parent_decks, smaller, extensions, p
            )
            smaller, parents = parents, new
            parent_decks, extensions = new_decks, new_extensions
        status = "none_found"
        note = ("Every eligible graph in the stated range had an identifying "
                "triple, and toggling the edge between deleted vertices rules "
                "out identifying pairs.")
    except Found as result:
        status, witness = "counterexample", result.args[0]
        note = ("Direct verification found at least three card types and a "
                "nonisomorphic rival for every triple of deleted vertices.")
    except BudgetExpired:
        if p["verifying"]:
            status = "error"
            note = "A candidate could not be independently certified before the deadline."
        else:
            status = "none_found"
            note = "The time guard stopped the search; only whole finalized blocks are counted."
    except Exception as exc:
        status = "error"
        note = "Search failed with %s: %s." % (type(exc).__name__, str(exc).rstrip("."))
    print(json.dumps({"status": status, "checked": checked(p, witness),
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
