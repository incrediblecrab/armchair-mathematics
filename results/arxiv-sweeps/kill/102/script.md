```python
import sys
import time

START = time.monotonic()
sys.dont_write_bytecode = True

import json
from collections import deque
from fractions import Fraction
from functools import reduce
from itertools import combinations
from math import gcd

MAX_ORDER = 18
deadline = START + 865  # Reserve time for independent verification and output.


class TimeUp(Exception):
    pass


def poll():
    if time.monotonic() >= deadline:
        raise TimeUp


def cases():
    # Strict reading: use the supplied construction blocks, with no parity
    # restriction, canonicalization, or merging of blocks. A one-block graph
    # is connected exactly at order one; every later step joins two nonempty parts.
    for n in range(1, MAX_ORDER + 1):
        poll()
        for m in range(1 if n == 1 else 2, n + 1):
            poll()
            for cuts in combinations(range(1, n), m - 1):
                poll()
                yield tuple(v - u for u, v in zip((0,) + cuts, cuts + (n,)))


def block_data(a):
    n, m = sum(a), len(a)
    neighbors, reps, diagonal, cross = ([0] * m for _ in range(4))
    local = set()
    end, later = n, 0
    for i in range(m - 1, -1, -1):
        poll()
        start = end - a[i]
        rep = reps[i] = 1 << start
        block = (1 << end) - rep
        # An even number of subsequent complements leaves this block
        # independent and joined to all earlier vertices.
        if (m - 1 - i) % 2 == 0:
            neighbors[i] = later | (rep - 1)
            later |= block
            within, cross[i] = 2, 1
        else:
            neighbors[i] = later | (block ^ rep)
            within, cross[i] = 1, 2
        # The final join puts every nonneighbor at distance two.
        t = 2 * (n - 1) - bin(neighbors[i]).count("1")
        diagonal[i] = t + (a[i] - 1) * within
        if a[i] >= 2:
            local.add(t - within)
        end = start
    return neighbors, reps, diagonal, cross, local


def block_width(neighbors, reps):
    # Twins in a block are comparable and interchangeable in any antichain.
    # Refine preorder ties between representatives by index; width is unchanged.
    m = len(reps)
    upper = [[] for _ in reps]
    for i in range(m):
        poll()
        for j in range(i + 1, m):
            if not (neighbors[i] & ~(neighbors[j] | reps[j])):
                upper[i].append(j)
            elif not (neighbors[j] & ~(neighbors[i] | reps[i])):
                upper[j].append(i)

    matched = [-1] * m

    def augment(i, seen):
        poll()
        for j in upper[i]:
            if not seen[j]:
                seen[j] = True
                if matched[j] < 0 or augment(matched[j], seen):
                    matched[j] = i
                    return True
        return False

    # Dilworth's matching formula on the full strict comparability relation.
    width = m
    for i in range(m):
        poll()
        if augment(i, [False] * m):
            width -= 1
    return width


def quotient_polynomial(a, diagonal, cross):
    # Coefficients throughout are in ascending order. The full characteristic
    # polynomial is this quotient polynomial times (X-local_i)^(a_i-1)
    # for each nonsingleton block, by splitting off its zero-sum subspace.
    #
    # For a leading quotient Q, maintain p=det(XI-Q) and
    # s=a_prefix^T adj(XI-Q) 1. Bordering Q by the next block gives
    # p_new=(X-q)p-b*d^2*s and s_new=b*p+(X-q+2*b*d)s.
    p, s = [1], []
    for b, q, d in zip(a, diagonal, cross):
        poll()
        pn, sn = [0] + p, [0] + s
        for j, c in enumerate(p):
            pn[j] -= q * c
            sn[j] += b * c
        k, h = b * d * d, 2 * b * d - q
        for j, c in enumerate(s):
            pn[j] -= k * c
            sn[j] += h * c
        p, s = pn, sn
    return p


def strip_local(p, values):
    # Exclude numerical values, including EVERY coincident quotient root;
    # never exclude a value merely on account of a singleton block.
    for v in sorted(values):
        while len(p) > 1:
            poll()
            q = [0] * (len(p) - 1)
            c = p[-1]
            for j in range(len(q) - 1, -1, -1):
                q[j], c = c, p[j] + v * c
            if c:
                break
            p = q
    return p


def primitive(p):
    while p and p[-1] == 0:
        p.pop()
    if not p:
        return p
    c = reduce(gcd, p, 0)
    if p[-1] < 0:
        c = -c
    return p if c == 1 else [v // c for v in p]


def gcd_over_q(f, g):
    a, b = primitive(f[:]), primitive(g[:])
    while b:
        poll()
        if len(b) == 1:
            return [1]
        while len(a) >= len(b):
            poll()
            k = len(a) - len(b)
            c = gcd(a[-1], b[-1])
            u, v = b[-1] // c, a[-1] // c
            r = [u * x for x in a]
            for j, x in enumerate(b):
                r[k + j] -= v * x
            a = primitive(r)
        a, b = b, a
    return a


def offending_layer(p, width):
    # Square-free factorization by multiplicity over Q suffices: gcd(p,p')
    # lowers every positive irreducible-factor exponent by exactly one.
    # The last nonconstant layer is square-free, and ALL its roots have
    # the same original multiplicity. Splitting it further is unnecessary.
    e = 1
    while len(p) > 1:
        poll()
        if e - 1 + len(p) - 1 <= width:
            return None
        g = gcd_over_q(p, [j * p[j] for j in range(1, len(p))])
        if g == [1]:
            return (p, e) if e > width else None
        p, e = g, e + 1
    return None


def direct_graph(a):
    if not a or any(type(b) is not int or b <= 0 for b in a):
        raise ValueError("invalid construction blocks")
    adj, blocks = [], []
    for b in a:
        poll()
        end = len(adj) + b
        block = range(len(adj), end)
        if not blocks:
            adj = [set() for _ in block]
        else:
            clique = set(block)
            union = adj + [clique - {u} for u in block]
            vertices = set(range(end))
            adj = [vertices - {u} - union[u] for u in range(end)]
        blocks.append(block)
    return adj, blocks


def direct_distances(adj):
    distances = []
    for s in range(len(adj)):
        poll()
        row = [-1] * len(adj)
        row[s] = 0
        queue = deque([s])
        while queue:
            poll()
            u = queue.popleft()
            for v in adj[u]:
                if row[v] < 0:
                    row[v] = row[u] + 1
                    queue.append(v)
        if -1 in row:
            raise ValueError("candidate graph is disconnected")
        distances.append(row)
    return distances


def direct_antichain(adj):
    n = len(adj)
    comparable = [[False] * n for _ in adj]
    for i in range(n):
        poll()
        for j in range(i + 1, n):
            comparable[i][j] = (adj[i] <= (adj[j] | {j}) or
                                adj[j] <= (adj[i] | {i}))
    # Stream subsets in descending size: the first antichain certifies width.
    for k in range(n, 0, -1):
        poll()
        for subset in combinations(range(n), k):
            poll()
            if not any(comparable[i][j] for i, j in combinations(subset, 2)):
                return subset
    raise ArithmeticError("no singleton antichain")


def full_charpoly(matrix):
    # Faddeev-LeVerrier on the actual vertex matrix, without block reduction.
    n = len(matrix)
    b = [[int(i == j) for j in range(n)] for i in range(n)]
    desc = [1]
    for k in range(1, n + 1):
        poll()
        cols = list(zip(*b))
        b = []
        for row in matrix:
            poll()
            b.append([sum(x * y for x, y in zip(row, col)) for col in cols])
        c, rem = divmod(-sum(b[i][i] for i in range(n)), k)
        if rem:
            raise ArithmeticError("nonintegral characteristic coefficient")
        desc.append(c)
        for i in range(n):
            b[i][i] += c
    return desc[::-1]


def divide_exact(f, h):
    if len(f) < len(h) or h[-1] != 1:
        raise ArithmeticError("candidate factor cannot divide")
    r, q = f[:], [0] * (len(f) - len(h) + 1)
    for k in range(len(q) - 1, -1, -1):
        poll()
        c = q[k] = r[k + len(h) - 1]
        for j, x in enumerate(h):
            r[k + j] -= c * x
    if any(r):
        raise ArithmeticError("candidate factor has nonzero remainder")
    return q


def directly_coprime(f, g):
    # Independent verifier arithmetic: ordinary Euclid with exact fractions.
    a, b = list(map(Fraction, f)), list(map(Fraction, g))
    while b:
        poll()
        while len(a) >= len(b):
            poll()
            k, c = len(a) - len(b), a[-1] / b[-1]
            for j, x in enumerate(b):
                a[k + j] -= c * x
            while a and not a[-1]:
                a.pop()
        a, b = b, a
    return len(a) == 1


def verify(a, width, h, exponent):
    adj, blocks = direct_graph(a)
    dist = direct_distances(adj)
    t = [sum(row) for row in dist]
    local = set()
    for block in blocks:
        poll()
        for u in block:
            for v in block:
                if u != v:
                    local.add(t[u] - dist[u][v])
    for v in local:
        poll()
        if sum(c * v**j for j, c in enumerate(h)) == 0:
            raise ArithmeticError("candidate factor contains a local value")

    antichain = direct_antichain(adj)
    if len(antichain) != width or exponent <= len(antichain):
        raise ArithmeticError("candidate does not exceed the verified width")
    if len(h) < 2 or h[-1] != 1:
        raise ArithmeticError("invalid root polynomial")

    dq = [row[:] for row in dist]
    for i, ti in enumerate(t):
        dq[i][i] += ti
    residual = full_charpoly(dq)
    for _ in range(exponent):
        poll()
        residual = divide_exact(residual, h)
    if not directly_coprime(h, [j * h[j] for j in range(1, len(h))]):
        raise ArithmeticError("root polynomial is not square-free")
    if not directly_coprime(h, residual):
        raise ArithmeticError("reported multiplicity is not exact")

    # h divides the characteristic polynomial of a real symmetric matrix,
    # so its smallest real root exists and specifies one exact eigenvalue.
    return {
        "alpha": list(a),
        "theta": {"polynomial_coefficients_ascending": h, "root": "smallest real root"},
        "multiplicity": exponent,
        "dilworth_number": width,
        "maximum_antichain_zero_based": list(antichain),
        "local_values": sorted(local),
    }


def main():
    global deadline
    count, last, current = 0, None, None
    verifying = False

    def result(status, note, witness=None):
        checked = (
            f"First {count} connected positive block compositions of orders "
            f"1 through {MAX_ORDER}, ordered by (order, block count, "
            f"lexicographic block-size tuple); last completed: "
            f"{list(last) if last is not None else 'none'}."
        )
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        for current in cases():
            poll()
            nb, reps, diagonal, cross, local = block_data(current)
            width = block_width(nb, reps)
            p = strip_local(quotient_polynomial(current, diagonal, cross), local)
            hit = offending_layer(p, width)
            if hit is not None:
                verifying = True
                deadline = START + 890
                witness = verify(current, width, *hit)
                count, last = count + 1, current
                return result("counterexample", "The full vertex matrix and a direct antichain search independently certify the violation.", witness)
            count, last = count + 1, current
        return result("none_found", "Every connected construction in the stated finite range satisfies the bound.")
    except TimeUp:
        if verifying:
            return result("error", f"Independent verification of {list(current)} reached its time limit.")
        return result("none_found", "The search stopped at its wall-time cutoff.")
    except Exception as exc:
        return result("error", f"Computation failed at {current} with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
