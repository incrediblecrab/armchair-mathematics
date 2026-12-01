```python
from time import monotonic

START = monotonic()

import json
from collections import defaultdict, deque

MAX_N = 128
deadline = START + 835  # Reserve time for independent verification and output.
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


class TimeUp(Exception):
    pass


def tick():
    if monotonic() >= deadline:
        raise TimeUp


def timed(iterable):
    for item in iterable:
        tick()
        yield item


# Use oblique lattice coordinates x,y >= 0, x+y <= n. Strictly glue only
# corresponding boundary points: interior edges with the same endpoints can
# remain distinct, and the two faces at n=1 are distinct.
#
# Strip r lies between x+y=r and x+y=r+1. On either sheet its face order is
# U_0,D_0,U_1,D_1,...,U_r. With p=(i,r-i), U_i has vertices
# p,p+(0,1),p+(1,0); D_i has vertices p,p+(1,-1),p+(1,0).
#
# Exact pruning lemma: give faces signs +1 and -1. Sum the vertex congruences
# over x+y <= r on the glued sphere. Fully included faces contribute 0 mod 3.
# In strip r each sheet has r+1 U faces contributing one corner each and r D
# faces contributing two each. Thus if the strip were monochromatic its
# contribution would be +/-2(3r+1), nonzero mod 3. The section x+y=r+1/2
# traverses the strip cyclically, so it crosses at least two folds.
# This holds from each of the three corners. Every edge crosses exactly two
# of these 3n sections: of x,y,n-x-y, two change by one and one is constant.
# Consequently exactly 3n folds requires exactly two crossings on EVERY section.
#
# Orbit: the three vertices incident to just two face corners are intrinsic.
# Each pair has a unique shortest edge path, its boundary side. For example,
# a length-n path from (0,0) to (n,0) must increase x at every step; then y
# cannot increase, so it stays zero. The other sides follow by symmetry.
# Their union, the seam, is invariant. Removing seam adjacencies from the
# face graph leaves the two connected sheets. Thus the orbit including global
# exchange is exactly B_n and its complement, without listing automorphisms.


def bit(word, r, side, j):
    # Cyclic bit order: front left-to-right, then back right-to-left.
    return (word >> (j if side == 0 else 4 * r + 1 - j)) & 1


def span(r, side, lo, hi):
    """Mask of sheet-local indices in [lo,hi), clipped to strip r."""
    lo, hi = max(0, lo), min(2 * r + 1, hi)
    if lo >= hi:
        return 0
    if side:
        m = 4 * r + 2
        lo, hi = m - hi, m - lo
    return (1 << hi) - (1 << lo)


def requirements(n, r, previous):
    """Close vertices on level r using the previous and incoming strips."""
    tests = []
    forbidden_cuts = 0
    for i in timed(range(r + 1)):
        boundary = i == 0 or i == r or r == n
        for sides in (((0, 1),) if boundary else ((0,), (1,))):
            old = sum(span(r - 1, s, 2 * i - 2, 2 * i + 1) for s in sides)
            new = (sum(span(r, s, 2 * i - 1, 2 * i + 2) for s in sides)
                   if r < n else 0)
            degree = popcount(old) + popcount(new)
            # 2*black == degree mod 3, and 2 is its own inverse mod 3.
            need = (2 * degree - popcount(old & previous)) % 3
            tests.append((new, need))
            if popcount(new) == 3 and need == 0:
                # All three incoming faces must agree. Forbid a cut before
                # any of them whose cyclic predecessor is also in the mask.
                forbidden_cuts |= new & ((new << 1) | (new >> (4 * r + 1)))
    return tests, forbidden_cuts


def passes(word, tests):
    return all(popcount(word & mask) % 3 == need
               for mask, need in timed(tests))


def horizontal_changes(previous, word, r, i):
    # The two sheet edges on level r between positions i and i+1.
    return sum(bit(previous, r - 1, s, 2 * i) ^ bit(word, r, s, 2 * i + 1)
               for s in (0, 1))


def encode(n, rows):
    witness = {
        "n": n,
        "encoding": "1=black; both sheets list rows U_0,D_0,U_1,D_1,...,U_r",
    }
    for s, name in enumerate(("front", "back")):
        words = []
        for r, row in timed(enumerate(rows)):
            words.append("".join(str(bit(row, r, s, j))
                                 for j in timed(range(2 * r + 1))))
        witness[name] = words
    return witness


def search(n):
    # The tip vertex forces opposite colors; global exchange fixes front=1.
    rows = [1]

    def visit(r, horizontal):
        tick()
        previous = rows[-1]
        tests, forbidden = requirements(n, r, previous)

        if r == n:
            if not passes(0, tests):
                return None
            base = sum(bit(previous, r - 1, 0, 2 * i) ^
                       bit(previous, r - 1, 1, 2 * i) for i in timed(range(n)))
            # The n strip sections already account for all 2n nonhorizontal
            # folds, each once. The base edges are identified, not doubled.
            if horizontal + base != n:
                return None
            if all(row == (1 << (2 * t + 1)) - 1
                   for t, row in timed(enumerate(rows))):
                return None
            return encode(n, rows)

        m = 4 * r + 2
        full = (1 << m) - 1
        slots = [j for j in timed(range(m)) if not (forbidden >> j) & 1]
        # Two cuts determine an interval and its complement. Stream the
        # choices; retain only the constraints and path of the current DFS.
        for h, a in timed(enumerate(slots)):
            for k in timed(range(h + 1, len(slots))):
                interval = (1 << slots[k]) - (1 << a)
                for word in (interval, full ^ interval):
                    # The folded tip edge on y=0 already crosses x=1/2.
                    # Both of these distinct horizontal edges cross it too.
                    if horizontal_changes(previous, word, r, 0) == 2:
                        continue
                    if not passes(word, tests):
                        continue
                    used = horizontal + sum(horizontal_changes(previous, word, r, i)
                                            for i in timed(range(r)))
                    if used > n:
                        continue
                    rows.append(word)
                    hit = visit(r + 1, used)
                    rows.pop()
                    if hit is not None:
                        return hit
        return None

    return visit(1, 0)


def verify(witness, expected_n):
    """Independent incidence construction; no strip masks or pruning tests."""
    n = witness["n"]
    if type(n) is not int or n != expected_n or n < 1:
        raise ValueError("invalid witness side length")

    corners = defaultdict(lambda: [0, 0])  # degree, black corner count
    edges = defaultdict(list)
    neighbors = defaultdict(set)

    for side, name in enumerate(("front", "back")):
        words = witness[name]
        if len(words) != n:
            raise ValueError("invalid witness sheet height")
        for r, word in timed(enumerate(words)):
            if len(word) != 2 * r + 1:
                raise ValueError("invalid witness row width")
            for j, color in timed(enumerate(word)):
                if color not in ("0", "1"):
                    raise ValueError("invalid witness color")
                x, y = j // 2, r - j // 2
                third = (x + 1, y - 1) if j % 2 else (x, y + 1)
                points = ((x, y), (x + 1, y), third)
                verts = []
                for a, b in points:
                    tag = 2 if a == 0 or b == 0 or a + b == n else side
                    v = (a, b, tag)
                    verts.append(v)
                    corners[v][0] += 1
                    corners[v][1] += int(color)
                for t in range(3):
                    u, v = verts[t], verts[(t + 1) % 3]
                    on_side = (u[0] == v[0] == 0 or u[1] == v[1] == 0 or
                               u[0] + u[1] == v[0] + v[1] == n)
                    key = (min(u, v), max(u, v), 2 if on_side else side)
                    edges[key].append((side, color))
                    neighbors[u].add(v)
                    neighbors[v].add(u)

    tips = []
    for v, (degree, black) in timed(corners.items()):
        if (black - (degree - black)) % 3:
            raise ValueError("witness violates a vertex congruence")
        if degree == 2:
            tips.append(v)
    if len(tips) != 3:
        raise ValueError("invalid reconstructed corner set")

    # Compute the invariant shortest-path edge union from the actual graph
    # and check that it is precisely the fold set of B_n.
    distances = []
    for source in tips:
        dist = {source: 0}
        queue = deque([source])
        while queue:
            tick()
            u = queue.popleft()
            for v in neighbors[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        distances.append(dist)

    folds = 0
    different = False
    for (u, v, _), incident in timed(edges.items()):
        if len(incident) != 2:
            raise ValueError("reconstructed edge does not have two incident faces")
        (s, c), (t, d) = incident
        intrinsic = False
        for i, j in ((0, 1), (0, 2), (1, 2)):
            di, dj = distances[i], distances[j]
            length = di[tips[j]]
            if di[u] + 1 + dj[v] == length or di[v] + 1 + dj[u] == length:
                intrinsic = True
                break
        if intrinsic != (s != t):
            raise ValueError("baseline fold set failed the intrinsic orbit check")
        folded = c != d
        folds += folded
        different |= folded != intrinsic
    if folds != 3 * n or not different:
        raise ValueError("witness failed the fold count or orbit exclusion")


def main():
    global deadline
    completed = 0
    active = None
    verifying = False
    status, witness = "none_found", None
    note = "No coloring outside the baseline orbit met all the conditions."
    try:
        for n in timed(range(1, MAX_N + 1)):
            active = n
            candidate = search(n)
            if candidate is not None:
                verifying = True
                deadline = START + 875
                verify(candidate, n)
                status, witness = "counterexample", candidate
                note = "Direct incidence verification confirmed the refuting coloring."
                break
            completed, active = n, None
    except TimeUp:
        if verifying:
            status = "error"
            note = "The candidate could not be verified before the wall-time cutoff."
        else:
            note = "The search reached its wall-time cutoff without a verified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = f"The computation failed with {type(exc).__name__}: {exc}."

    checked = (f"All integers 1 <= n <= {completed}, exhaustively up to color exchange"
               if completed else "No fully exhausted side lengths")
    if active is not None:
        checked += f"; n={active} visited but not exhausted"
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
