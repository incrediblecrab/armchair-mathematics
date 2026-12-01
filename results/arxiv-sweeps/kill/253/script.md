```python
from time import monotonic

DEADLINE = monotonic() + 885  # Leave margin for unwinding and printing JSON.

import json
from itertools import combinations
from math import comb


class TimeUp(Exception):
    pass


class Found(Exception):
    pass


def tick():
    if monotonic() >= DEADLINE:
        raise TimeUp


def bits(mask):
    while mask:
        tick()
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


# G consists of the UNSELECTED pairs. Every triangle of G is a compulsory
# selected triple; every other triple is already dominated by a selected pair.
# The still-undominated pairs are precisely the edges in no triangle ("free"
# edges). An extra triple covers at most two free edges, necessarily incident.
def make_witness(g, limit):
    n = len(g)
    free = g.copy()
    pairs, triples = [], []

    for i, j in combinations(range(n), 2):
        tick()
        if not (g[i] & (1 << j)):
            pairs.append([i + 1, j + 1])

    def add(i, j, k):
        triples.append(sorted((i + 1, j + 1, k + 1)))

    for i, j, k in combinations(range(n), 3):
        tick()
        if g[i] & (1 << j) and g[i] & (1 << k) and g[j] & (1 << k):
            add(i, j, k)
            free[i] &= ~((1 << j) | (1 << k))
            free[j] &= ~((1 << i) | (1 << k))
            free[k] &= ~((1 << i) | (1 << j))

    # A component with m free edges needs at least ceil(m/2) extra triples.
    # Attain this by pairing edges at DFS vertices bottom-up. A child either
    # consumes its parent edge or passes that edge up for pairing.
    seen = set()

    def visit(v, parent):
        tick()
        seen.add(v)
        pending = []
        while free[v]:
            tick()
            b = free[v] & -free[v]
            w = b.bit_length() - 1
            free[v] ^= b
            free[w] ^= 1 << v
            if w in seen or not visit(w, v):
                pending.append(w)

        while len(pending) >= 2:
            tick()
            add(v, pending.pop(), pending.pop())
        if pending:
            w = pending.pop()
            if parent is not None:
                add(v, w, parent)
                return True
            for u in range(n):
                tick()
                if u != v and u != w:
                    add(v, w, u)
                    break
        return False

    for v in range(n):
        tick()
        if v not in seen:
            visit(v, None)

    if len(pairs) + len(triples) <= limit:
        return {"n": n, "pairs": pairs, "triples": triples}
    return None


def verify(witness, expected_n):
    # Strict reading: distinct 2- and 3-subsets of {1,...,n}, only the stated
    # incidence edges, and self-domination by membership. Equality is no refutation.
    n = witness["n"]
    if type(n) is not int or n != expected_n or n < 3:
        raise ValueError("invalid witness order")

    def read_sets(rows, size):
        result = set()
        for row in rows:
            tick()
            u = tuple(row)
            if (len(u) != size or any(type(x) is not int or not 1 <= x <= n for x in u)
                    or tuple(sorted(set(u))) != u or u in result):
                raise ValueError("invalid or duplicate witness vertex")
            result.add(u)
        return result

    pairs = read_sets(witness["pairs"], 2)
    triples = read_sets(witness["triples"], 3)
    if len(pairs) + len(triples) >= n * (n - 1) // 2 - (n + 1) ** 2 // 8:
        raise ValueError("witness does not beat the conjectured minimum")

    for i, j in combinations(range(1, n + 1), 2):
        tick()
        if (i, j) not in pairs:
            for t in triples:
                tick()
                if i in t and j in t:
                    break
            else:
                raise ValueError("undominated pair")
    for t in combinations(range(1, n + 1), 3):
        tick()
        if t not in triples and not any(p in pairs for p in combinations(t, 2)):
            raise ValueError("undominated triple")


def hosts(k):
    # Stream adjacency matrices, retaining at least one labeling per isomorphism
    # class. At row i, vertices tied on earlier adjacency form contiguous cells.
    # Pick a maximum-degree vertex of the first cell, then put its neighbors
    # first within each remaining cell. Neither choice loses an unlabeled graph.
    h = [0] * k

    def rows(i):
        tick()
        if i == k:
            yield h
            return
        old = h[i]
        cap = k - 1
        for j in range(i):
            tick()
            if not ((old ^ h[j]) & ((1 << j) - 1)):
                cap = min(cap, h[j].bit_count())
        tied = 0
        for j in range(i + 2, k):
            tick()
            if h[j] == h[j - 1]:
                tied |= 1 << j

        for z in range(1 << (k - i - 1)):
            tick()
            up = z << (i + 1)
            if up & ~(up << 1) & tied or old.bit_count() + z.bit_count() > cap:
                continue
            h[i] = old | up
            for j in bits(up):
                h[j] |= 1 << i
            yield from rows(i + 1)
            for j in bits(up):
                h[j] ^= 1 << i
            h[i] = old

    yield from rows(0)


def has_independent(h, mask, need):
    tick()
    if need == 0:
        return True
    while mask.bit_count() >= need:
        tick()
        b = mask & -mask
        mask ^= b
        if has_independent(h, mask & ~h[b.bit_length() - 1], need - 1):
            return True
    return False


def profiles(h, free, lower=0):
    # Stream neighborhoods S in increasing mask order. No subset table.
    k = len(h)

    def walk(s, top, isolated, edges, credit):
        tick()
        if (s | ((1 << top) - 1)) < lower:
            return
        if s >= lower:
            yield s, 2 * s.bit_count() - isolated.bit_count() - 2 * edges, credit
        for v in range(top):
            tick()
            b = 1 << v
            nbr = s & h[v]
            iso = (isolated & ~nbr) | (0 if nbr else b)
            # v is smaller than every vertex already in s, so each free host
            # edge has a unique bit indexed by k*smaller + larger.
            yield from walk(s | b, v, iso, edges + nbr.bit_count(),
                            credit | ((s & free[v]) << (k * v)))

    yield from walk(0, k, 0, 0, 0)


class Progress:
    def __init__(self):
        self.done = []
        self.n = self.a = self.through = None
        self.classes = []
        self.blocks = 0

    def describe(self):
        text = ("Tested for size strictly below C(n,2)-floor((n+1)^2/8); "
                f"fully exhausted n values: {self.done}")
        if self.n is not None:
            text += (f"; n={self.n}: exhausted independence numbers {self.classes} "
                     "of the unselected-pair graph")
            if self.a is not None:
                text += (f"; for independence number {self.a}, completed the first "
                         f"{self.blocks} host matrices in hosts({self.n - self.a}) order")
                if self.through is not None:
                    text += (f", then exhausted sorted neighborhood vectors through "
                             f"{list(self.through)} inclusive in the next matrix")
        return text


def search_host(h, n, a, want, progress):
    # Write G as an independent set I of maximum size a and its host H=G-I.
    # For any graph with e edges, t triangles and f free edges, 2(e-t)-f
    # upper-bounds twice the saving relative to selecting all pairs.
    k = len(h)
    full = (1 << k) - 1
    free = [0] * k
    twice_e = six_t = twice_f = 0
    for i, nbr in enumerate(h):
        tick()
        twice_e += nbr.bit_count()
        for j in bits(nbr):
            common = nbr & h[j]
            six_t += common.bit_count()
            if not common:
                free[i] |= 1 << j
        twice_f += free[i].bit_count()
    f = twice_f // 2
    base = twice_e - 2 * (six_t // 6) - f

    # Adding a vertex of I with neighborhood S adds |S| edges, e(H[S])
    # triangles, and one free cross-edge per isolated vertex of H[S].
    # Thus its additive gain p is the value yielded by profiles, and p<=|S|.
    # Additionally, each formerly free host edge earns one credit, ONCE, if
    # both endpoints occur together in at least one chosen neighborhood.
    if base + f + a * k < want or has_independent(h, full, a + 1):
        return

    best_p = best_pc = best_2pc = 0
    for _, p, credit in profiles(h, free):
        tick()
        c = credit.bit_count()
        best_p = max(best_p, p)
        best_pc = max(best_pc, p + c)
        best_2pc = max(best_2pc, 2 * p + c)

    chosen = []
    limit = comb(n, 2) - want // 2

    def extend(left, score, credited, neighbors, lower):
        tick()
        used = credited.bit_count()
        # New distinct credits are bounded both by f-used and by the sum of
        # individual credit counts. Their average is also a valid upper bound.
        extra = min(left * best_p + f - used, left * best_pc,
                    (left * best_2pc + f - used) // 2)
        if score + used + extra < want:
            return
        if left == 0:
            if neighbors != full:  # Otherwise I was not maximal.
                return
            g = h.copy() + chosen
            for i, s in enumerate(chosen, k):
                tick()
                for j in bits(s):
                    g[j] |= 1 << i
            w = make_witness(g, limit)
            if w is not None:
                verify(w, n)
                raise Found(w)
            return

        # Vertices of I are interchangeable; equal neighborhoods are allowed.
        for s, p, credit in profiles(h, free, lower):
            tick()
            chosen.append(s)
            extend(left - 1, score + p, credited | credit, neighbors | s, s)
            progress.through = tuple(chosen) + (full,) * (left - 1)
            chosen.pop()

    extend(a, base, 0, 0, 0)


def search(progress):
    # The given all-n construction rules out a minimum ABOVE the formula.
    # Only strictly smaller dominating sets need to be sought.
    for n in range(11, 17):
        tick()
        progress.n = n
        progress.classes = []
        want = 2 * ((n + 1) ** 2 // 8 + 1)
        # Constant-cost small-alpha cases first, then increasing host size.
        for a in [1, 2] + list(range(n, 2, -1)):
            tick()
            progress.a, progress.blocks, progress.through = a, 0, None
            k = n - a

            # With alpha<=2 there is no independent triple. Counting triples
            # having both an edge and a nonedge gives
            # 2(e-t) = sum_v d(v)*(n-d(v)) - 2*C(n,3).
            small_alpha = a <= 2 and n * (n * n // 4) - 2 * comb(n, 3) < want

            # Removing at most one edge per triangle leaves a triangle-free
            # host, so e(H)-t(H) <= floor(k^2/4) by Mantel's theorem.
            if not small_alpha and 2 * (k * k // 4) + a * k >= want:
                for h in hosts(k):
                    tick()
                    search_host(h, n, a, want, progress)
                    progress.blocks += 1
                    progress.through = None
            progress.classes.append(a)
            progress.a = None
        progress.done.append(n)
        progress.n = None


def main():
    progress = Progress()
    witness = None
    try:
        search(progress)
        status, note = "none_found", "The specified finite search was exhausted."
    except TimeUp:
        status, note = "none_found", "The time cutoff was reached without a verified counterexample."
    except Found as found:
        witness = found.args[0]
        status, note = "counterexample", "The smaller dominating set was verified directly by incidence."
    except Exception as exc:
        status, note = "error", f"Search failed with {type(exc).__name__}: {exc}."
    print(json.dumps({"status": status, "checked": progress.describe(),
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
