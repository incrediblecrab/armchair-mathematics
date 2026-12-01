```python
from time import monotonic

START = monotonic()
SEARCH_LIMIT = START + 865
VERIFY_LIMIT = START + 885

import json
from itertools import permutations


class TimeUp(Exception):
    pass


def poll(limit=SEARCH_LIMIT):
    if monotonic() >= limit:
        raise TimeUp


class Graph:
    def __init__(self, n):
        self.perms = list(permutations(range(1, n + 1)))
        index = {p: i for i, p in enumerate(self.perms)}
        self.up = [{} for _ in self.perms]
        self.down = [[] for _ in self.perms]
        self.room = []

        intervals = [(a, b) for a in range(n) for b in range(a + 1, n)]
        lanes = [(a, b, 1 << (5 * k)) for k, (a, b) in enumerate(intervals)]
        self.guard = 16 * sum(unit for _, _, unit in lanes)
        self.weight = {
            (a, b): sum(unit for i, j, unit in lanes if i <= a and b <= j)
            for a, b in intervals
        }

        for v, p in enumerate(self.perms):
            poll()
            self.room.append(sum(p[a] < p[b] for a, b in intervals))
            for a in range(n - 1):
                # Covers are the successive record lows among entries > p[a].
                ceiling = n + 1
                for b in range(a + 1, n):
                    if p[a] < p[b] < ceiling:
                        ceiling = p[b]
                        q = list(p)
                        q[a], q[b] = q[b], q[a]
                        z = index[tuple(q)]
                        self.up[v][a, b] = z
                        self.down[z].append((v, (a, b)))


# For each variable interval I, c[I] counts steps whose choice lies wholly in I.
# This is the attained minimum of the exponent sum on I. Conversely, a monomial
# of the right degree is feasible if all its interval sums are >= c[I]:
# match steps to variable copies by Hall's theorem. For any subset of steps,
# their allowed variables split into interval components; each component has
# enough copies for all selected steps lying in it.
# Thus support(A) is contained in support(B) iff c_A >= c_B componentwise.
# Appending the same steps preserves STRICT domination as well as equality.
def insert_maximal(front, x, guard):
    poll()
    if x in front:
        return
    remove = []
    for y in front:
        poll()
        # Counts are 0..8. In each five-bit lane, 16+a-b has its guard
        # bit set iff a >= b, with neither borrow nor carry between lanes.
        if ((guard + x - y) & guard) == guard:
            return
        if ((guard + y - x) & guard) == guard:
            remove.append(y)
    front.difference_update(remove)
    front.add(x)


def layers_from(g, u, d):
    layers = [{u: {0}}]
    for _ in range(d):
        nxt = {}
        for v, profiles in layers[-1].items():
            for step, z in g.up[v].items():
                front = nxt.setdefault(z, set())
                delta = g.weight[step]
                for x in profiles:
                    insert_maximal(front, x + delta, g.guard)
        layers.append(nxt)
    return layers


def has_slide(g, layers, u, w):
    final = layers[-1][w]
    d = len(layers) - 1
    word = [None] * d

    def replay(profile):
        a, b = word[0]
        p, q = g.perms[u][a], g.perms[u][b]
        v = u
        for step in word[1:]:
            v = g.up[v].get(step)
            if v is None:
                return False
        t = tuple(sorted((g.perms[v].index(p), g.perms[v].index(q))))
        return (
            g.up[v].get(t) == w
            and word[1:] + [t] != word
            and profile - g.weight[word[0]] + g.weight[t] in final
        )

    # Keeping profiles did not select representatives: visit every predecessor
    # realizing the required prefix profile, including all ties.
    def backtrack(k, v, profile, full):
        poll()
        if k == 0:
            return replay(full)
        for prev, step in g.down[v]:
            prefix = profile - g.weight[step]
            if prefix in layers[k - 1].get(prev, ()):
                word[k - 1] = step
                if backtrack(k - 1, prev, prefix, full):
                    return True
        return False

    return any(backtrack(d, w, x, x) for x in final)


def verify(u, w):
    """Independent enumeration: literal covers, product supports, and words."""
    n = len(u)

    def inversions(p):
        return sum(x > y for i, x in enumerate(p) for y in p[i + 1:])

    d = inversions(w) - inversions(u)
    row = {w}
    forward = {}
    for _ in range(d):
        parents = set()
        for v in row:
            poll(VERIFY_LIMIT)
            for b in range(1, n):
                for a in range(b):
                    hi, lo = v[a], v[b]
                    if hi <= lo or any(lo < x < hi for x in v[a + 1:b]):
                        continue
                    p = list(v)
                    p[a], p[b] = lo, hi
                    p = tuple(p)
                    parents.add(p)
                    forward.setdefault(p, []).append(((a, b), v))
        row = parents
    if u not in row:
        raise ValueError("independent enumeration found no chain")

    # A set bit encodes an exponent vector in base d+1. The last exponent
    # is determined by the degree. OR takes the union over variable choices.
    shifts = [(d + 1) ** k for k in range(n - 2)] + [0]
    word = []

    def chains(v, support):
        poll(VERIFY_LIMIT)
        if v == w:
            yield tuple(word), support
            return
        for step, z in forward[v]:
            a, b = step
            product = 0
            for k in range(a, b):
                product |= support << shifts[k]
            word.append(step)
            yield from chains(z, product)
            word.pop()

    union = total = 0
    maximal = set()
    for _, s in chains(u, 1):
        total += 1
        union |= s
        if s in maximal:
            continue
        smaller = []
        for t in maximal:
            poll(VERIFY_LIMIT)
            common = s & t
            if common == s:
                break
            if common == t:
                smaller.append(t)
        else:
            maximal.difference_update(smaller)
            maximal.add(s)

    if not total or union in maximal or len(maximal) < 2:
        raise ValueError("independent monomial enumeration did not verify badness")

    competing = {word for word, s in chains(u, 1) if s in maximal}
    for path in competing:
        poll(VERIFY_LIMIT)
        a, b = path[0]
        # The final exchange must use these values' positions in w. Membership
        # checks the entire alternative word against independently listed chains.
        last = tuple(sorted((w.index(u[a]), w.index(u[b]))))
        alternative = path[1:] + (last,)
        if alternative != path and alternative in competing:
            raise ValueError("independent enumeration found a competing slide")

    return {
        "n": n, "u": u, "w": w, "length": d, "chains": total,
        "competing_chains": len(competing), "maximal_monomial_sets": len(maximal),
    }


def main():
    done = []
    last = None

    def result(status, note, witness=None):
        checked = (
            "For 1<=n<=7, all reachable pairs of length 0 or 1 (unique chain); "
            "all reachable pairs in the completed (n,length) blocks "
            + json.dumps(done, separators=(",", ":"))
        )
        if last is not None:
            n, d, u, w = last
            checked += (
                f"; in block ({n},{d}), all reachable pairs through "
                f"(u,w)={json.dumps([u, w], separators=(',', ':'))} "
                "inclusive in lexicographic (u,w) order"
            )
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        graphs = {}
        jobs = []
        for n in range(3, 8):
            g = graphs[n] = Graph(n)
            counts = [1] * len(g.perms)
            for d in range(1, min(8, n * (n - 1) // 2) + 1):
                poll()
                counts = [sum(counts[z] for z in edges.values()) for edges in g.up]
                if d >= 2:
                    # Cheapest estimated block first: length times exact chain count.
                    jobs.append((d * sum(counts), n, d))

        for _, n, d in sorted(jobs):
            g = graphs[n]
            for u, p in enumerate(g.perms):
                poll()
                if g.room[u] < d:
                    continue
                layers = layers_from(g, u, d)
                for w in sorted(layers[-1]):
                    poll()
                    # A finite family realizes its union iff it has one
                    # distinct inclusion-maximal set.
                    if len(layers[-1][w]) > 1 and not has_slide(g, layers, u, w):
                        witness = verify(p, g.perms[w])
                        last = (n, d, p, g.perms[w])
                        return result(
                            "counterexample",
                            "Direct enumeration verified badness and ruled out every slide between distinct competing chains.",
                            witness,
                        )
                    last = (n, d, p, g.perms[w])
            done.append((n, d))
            last = None
        return result("none_found", "The search exhausted the stated range.")
    except TimeUp:
        return result("none_found", "The wall-time cutoff stopped the search without a verified counterexample.")
    except Exception as exc:
        return result("error", f"{type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")), flush=True)
```
