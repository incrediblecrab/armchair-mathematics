```python
import time

START = time.monotonic()
SEARCH_END = START + 770
HARD_END = START + 870

import json
from itertools import combinations
from math import comb


# A base tree has a spine with one extra leaf at each end. Between the
# ends are 2h oriented blocks. A block's list of extra leaf counts is
# [a, 0, ..., 0, b] (g zeros), or its reversal. Finally, attach k new
# leaves to EVERY base vertex, including its leaves (a rooted product).
#
# Reversing any block preserves both bipartition sizes because g is odd.
# The degree sequence is fixed too. Thus all candidates in a batch
# already agree on the entire two-color contribution.
P = (1 << 61) - 1
Q0 = 1000003
MAX_N = 640
COLORS = range(4)


class Budget(Exception):
    pass


def poll(end=HARD_END):
    if time.monotonic() >= end:
        raise Budget


def require(condition, message):
    if not condition:
        raise ValueError(message)


def order(h, g, a, b, k):
    return (4 + 2 * h * (g + 2 + a + b)) * (k + 1)


def bits(index, h):
    return tuple((index >> j) & 1 for j in reversed(range(h)))


def blocks(g, a, b):
    block = (a,) + (0,) * g + (b,)
    return block, block[::-1]


def parents(h, g, a, b, k, i, j):
    # The two halves are specified from the outside inward.
    block = blocks(g, a, b)
    word = bits(i, h) + tuple(1 - d for d in reversed(bits(j, h)))
    counts = [1]
    for d in word:
        counts.extend(block[d])
    counts.append(1)
    par = []

    def base_vertex(parent):
        v = len(par)
        par.append(parent)
        par.extend([v] * k)
        return v

    spine = -1
    for leaves in counts:
        poll()
        spine = base_vertex(spine)
        for _ in range(leaves):
            poll()
            base_vertex(spine)
    require(len(par) == order(h, g, a, b, k), "Expansion has wrong order")
    return par


def transfer_data(g, a, b, k, palette, q, mod):
    # Restrict to one palette FIRST. Given base color c, all k private
    # leaves sum independently, replacing x_c by y_c=x_c*(sum x-x_c)^k.
    # A spine site with d base leaves then weighs y_c*(sum y-y_c)^d.
    def reduce(x):
        return x if mod is None else x % mod

    x = tuple(pow(q, c, mod) for c in palette)
    sx = sum(x)
    y = tuple(reduce(v * pow(sx - v, k, mod)) for v in x)
    sy = sum(y)

    def weights(d):
        return tuple(reduce(v * pow(sy - v, d, mod)) for v in y)

    w = {d: weights(d) for d in {0, 1, a, b}}
    transfers = tuple(tuple(w[d] for d in block) for block in blocks(g, a, b))
    return w[1], transfers


def append_block(row, block, mod):
    for w in block:
        poll()
        s = sum(row)
        if mod is None:
            row = tuple((s - v) * u for v, u in zip(row, w))
        else:
            row = tuple((s - v) * u % mod for v, u in zip(row, w))
    return row


def half_rows(h, g, a, b, k):
    cap, transfers = transfer_data(g, a, b, k, COLORS, Q0, P)
    rows = [cap]
    for _ in range(h):
        poll(SEARCH_END)
        nxt = []
        for row in rows:
            poll(SEARCH_END)
            for block in transfers:
                nxt.append(append_block(row, block, P))
        rows = nxt
    return rows


def complements(rows):
    out = []
    for row in rows:
        poll()
        s = sum(row)
        out.append(tuple((s - v) % P for v in row))
    return out


def key4(left, right_complement):
    a, b, c, d = left
    e, f, g, h = right_complement
    return (a * e + b * f + c * g + d * h) % P


def exact_B(params, i, j):
    h, g, a, b, k = params
    n = order(*params)
    # A coefficient is at most 4^n, strictly less than this radix.
    # One integer per t-degree therefore represents the full polynomial.
    q = 1 << (2 * n + 1)
    left, right = bits(i, h), bits(j, h)
    exact = [0] * 5
    for m in range(2, 5):
        allowed = 0
        for palette in combinations(COLORS, m):
            poll()
            cap, transfers = transfer_data(g, a, b, k, palette, q, None)
            u = v = cap
            for d, e in zip(left, right):
                poll()
                u = append_block(u, transfers[d], None)
                v = append_block(v, transfers[e], None)
            sv = sum(v)
            allowed += sum(z * (sv - w) for z, w in zip(u, v))
        # A coloring using s colors was counted in C(4-s,m-s) palettes.
        exact[m] = allowed - sum(comb(4 - s, m - s) * exact[s]
                                 for s in range(2, m))
    return tuple(exact)


def validate_tree(par):
    require(bool(par) and par[0] == -1, "Missing root")
    for v in range(1, len(par)):
        poll()
        # One edge to an earlier vertex implies simple, connected, acyclic.
        require(0 <= par[v] < v, "Invalid tree parent")


def canonical_tree(par):
    # Unrooted isomorphism check on the expanded, unmarked tree.
    validate_tree(par)
    n = len(par)
    adj = [[] for _ in par]
    size = [1] * n
    largest = [0] * n
    for v in range(n - 1, 0, -1):
        poll()
        p = par[v]
        adj[p].append(v)
        adj[v].append(p)
        size[p] += size[v]
        largest[p] = max(largest[p], size[v])
    codes = []
    for root in range(n):
        poll()
        if 2 * max(largest[root], n - size[root]) > n:
            continue
        traversal = [(root, -1)]
        for v, p in traversal:
            poll()
            traversal.extend((u, v) for u in adj[v] if u != p)
        code = [""] * n
        for v, p in reversed(traversal):
            poll()
            code[v] = "(" + "".join(sorted(code[u] for u in adj[v] if u != p)) + ")"
        codes.append(code[root])
    return min(codes)


def definition_B(par):
    # Independent verifier: introduce individual vertices on the explicit
    # tree. Remember the colors of vertices with unprocessed children,
    # and the actual used-color mask. No block formula or palette inversion.
    validate_tree(par)
    width = 2 * len(par) + 1
    last = [-1] * len(par)
    for v in range(1, len(par)):
        poll()
        last[par[v]] = v
    live = []
    states = {((), 0): 1}
    for v, p in enumerate(par):
        poll()
        slot = live.index(p) if p >= 0 else -1
        drop = p >= 0 and last[p] == v
        keep_v = last[v] > v
        nxt = {}
        for (boundary, mask), poly in states.items():
            poll()
            forbidden = boundary[slot] if p >= 0 else -1
            rest = boundary[:slot] + boundary[slot + 1:] if drop else boundary
            for c in COLORS:
                if c != forbidden:
                    key = (rest + (c,) if keep_v else rest, mask | (1 << c))
                    nxt[key] = nxt.get(key, 0) + (poly << (width * c))
        if drop:
            live.pop(slot)
        if keep_v:
            live.append(v)
        states = nxt
    result = [0] * 5
    for (boundary, mask), poly in states.items():
        require(not boundary, "Unfinished coloring frontier")
        result[bin(mask).count("1")] += poly
    return tuple(result)


def literal_B(par):
    # Used only on a smallest member; enumerate proper maps individually.
    n = len(par)
    coeff = [[0] * (3 * n + 1) for _ in range(5)]
    color = [-1] * n

    def visit(v, exponent, mask):
        if v == n:
            coeff[bin(mask).count("1")][exponent] += 1
            return
        poll()
        forbidden = color[par[v]] if v else -1
        for c in COLORS:
            if c != forbidden:
                color[v] = c
                visit(v + 1, exponent + c, mask | (1 << c))

    visit(0, 0, 0)
    width = 2 * n + 1
    return tuple(sum(x << (width * e) for e, x in enumerate(row)) for row in coeff)


def crosscheck():
    for params in ((1, 1, 0, 1, 0), (1, 3, 0, 1, 0),
                   (1, 1, 1, 2, 0), (1, 1, 0, 1, 1), (2, 1, 0, 1, 2)):
        rows = half_rows(*params)
        right = complements(rows)
        n = order(*params)
        width = 2 * n + 1
        digit = (1 << width) - 1
        for i in range(len(rows)):
            for j in range(i, len(rows)):
                poll()
                par = parents(*params, i, j)
                value = exact_B(params, i, j)
                require(value == definition_B(par), "Expanded-tree count disagrees")
                if n == 12 and i == j == 0:
                    require(value == literal_B(par), "Literal enumeration disagrees")
                packed = sum(value)
                residue = 0
                for e in range(3 * n, -1, -1):
                    poll()
                    residue = (residue * Q0 + ((packed >> (width * e)) & digit)) % P
                require(residue == key4(rows[i], right[j]), "Screen disagrees")


def batches():
    for h in range(1, 12):
        for r in range(1, 65):
            poll(SEARCH_END)
            for mode in range(3):
                if mode == 0:
                    g, a, b, k = 2 * r - 1, 0, 1, 0
                elif mode == 1:
                    if r == 1:
                        continue
                    g, a, b, k = 1, r - 1, r, 0
                else:
                    g, a, b, k = 1, 0, 1, r
                params = (h, g, a, b, k)
                if order(*params) <= MAX_N:
                    yield (h, r, mode), params


def search(progress):
    for label, params in batches():
        progress["current"] = label
        progress["prefix"] = 0
        rows = half_rows(*params)
        right = complements(rows)
        m = len(rows)
        seen = {}
        for i, row in enumerate(rows):
            poll(SEARCH_END)
            for j in range(i, m):
                poll(SEARCH_END)
                key = key4(row, right[j])
                # This is B(Q0,1) mod P. Unequal residues prove inequality;
                # equal residues alone never decide equality.
                prev = seen.get(key)
                index = i * m + j
                if prev is None:
                    seen[key] = index
                else:
                    bucket = [prev] if isinstance(prev, int) else prev
                    current = exact_B(params, i, j)
                    for old in bucket:
                        poll()
                        u, v = divmod(old, m)
                        if current != exact_B(params, u, v):
                            continue
                        progress["verifying"] = True
                        t = parents(*params, u, v)
                        s = parents(*params, i, j)
                        require(canonical_tree(t) != canonical_tree(s),
                                "Duplicate isomorphism class in batch")
                        require(definition_B(t) == current == definition_B(s),
                                "Independent witness verification disagrees")
                        return {"encoding": "parent arrays, vertices numbered from 0",
                                "T": t, "U": s, "h_g_a_b_k": params,
                                "half_indices": [[u, v], [i, j]]}
                    bucket.append(index)
                    seen[key] = bucket
                progress["prefix"] += 1
        progress["total"] += progress["prefix"]
        progress["done"] += 1
        progress["current"] = None
        progress["prefix"] = 0
        del seen
    return None


def coverage(p):
    text = (
        "Within-batch comparisons of capped caterpillar rooted products: "
        "base spine leaf counts [1], then 2h independently oriented copies of "
        "[a]+[0]*g+[b], then [1]; add k leaves at every base vertex. "
        "Lexicographic (h,r,mode), 1<=h<=11, 1<=r<=64, modes 0,1,2 give "
        "(g,a,b,k)=(2r-1,0,1,0),(1,r-1,r,0),(1,0,1,r), respectively; "
        "omit mode 1 at r=1 and orders above 640. Each batch orders the two "
        "outside-in h-bit half indices lexicographically as i<=j, MSB first, "
        "0=forward. Fully compared the first %d admissible batches (%d trees)."
        % (p["done"], p["total"])
    )
    if p["current"] is not None:
        text += " In batch %s fully compared the first %d trees to their predecessors." % (
            p["current"], p["prefix"])
    return text


def main():
    progress = {"done": 0, "total": 0, "current": None, "prefix": 0,
                "verifying": False}
    witness = None
    try:
        crosscheck()
        witness = search(progress)
        if witness is None:
            status, note = "none_found", "No pair in the stated coverage refuted the conjecture."
        else:
            status, note = "counterexample", "The expanded nonisomorphic trees have independently verified identical coefficient counts."
    except Budget:
        if progress["verifying"]:
            status, note = "error", "The time limit interrupted independent verification of a candidate."
        else:
            status, note = "none_found", "The time budget ended the search at the stated completed prefix."
    except Exception as exc:
        status, note = "error", "Search failed with %s: %s." % (type(exc).__name__, exc)
    print(json.dumps({"status": status, "checked": coverage(progress),
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
