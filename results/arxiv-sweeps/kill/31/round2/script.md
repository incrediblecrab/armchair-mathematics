```python
import time

START = time.monotonic()
DEADLINE = START + 770  # Reserve time for independent witness verification.

import json
from fractions import Fraction
from functools import lru_cache


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Deadline


def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b


def submasks(x):
    y = x
    while True:
        yield y
        if not y:
            return
        y = (y - 1) & x


def prime_factors(n):
    p = 2
    while p * p <= n:
        tick()
        if n % p == 0:
            yield p
            while n % p == 0:
                tick()
                n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        yield n


def boundary_rank(faces, p, exceptional):
    """Sparse signed boundary, including the augmentation on singleton faces."""
    pivots = {}
    for face in faces:
        tick()
        col = {}
        sign = 1
        for b in bits(face):
            col[face ^ b] = sign if not p else sign % p
            sign = -sign
        while col:
            tick()
            i = max(col)
            old = pivots.get(i)
            if old is None:
                pivots[i] = col
                if not p:
                    a = col[i]
                    exceptional.update(prime_factors(abs(a.numerator)))
                    exceptional.update(prime_factors(a.denominator))
                break
            a, b = col[i], old[i]
            if p:
                scale = a * pow(b, -1, p) % p
            else:
                scale = a if b == 1 else -a if b == -1 else Fraction(a) / b
            for j, v in old.items():
                t = col.get(j, 0) - scale * v
                if p:
                    t %= p
                if t:
                    col[j] = t
                else:
                    col.pop(j, None)
    return len(pivots)


def highest(levels):
    """Highest nonzero reduced homology over ANY field; None means acyclic."""
    bad = set()

    def ranks(p):
        return [0] + [boundary_rank(f, p, bad) for f in levels[1:]] + [0]

    generic = ranks(0)
    best = None
    # Outside bad, the rational elimination replays with the same pivots.
    # Characteristic two also detects every nonzero rational Betti number.
    for p in sorted(bad | {2}):
        tick()
        r = ranks(p) if p in bad else generic
        for k in range(len(levels) - 1, -1, -1):
            beta = len(levels[k]) - r[k] - r[k + 1]
            if beta < 0:
                raise ArithmeticError("negative Betti number")
            if beta:
                if best is None or k - 1 > best[0]:
                    best = (k - 1, p, beta)
                break
    return best


split_done = -1
tree_runs = []


def coverage():
    parts = []
    if split_done >= 0:
        parts.append(
            f"Split graphs: three-independent-vertex incidence support masks "
            f"0..{split_done} inclusive (bit t denotes the presence of a clique "
            f"vertex with three-bit neighborhood t), arbitrary multiplicities, "
            f"all fields and restrictions; independent-only restrictions by the "
            f"2-skeleton formula."
        )
    for name, types, last in tree_runs:
        if last >= 0:
            parts.append(
                f"{name}: subtree masks {types} in least-to-most significant "
                f"base-4 digit order, multiplicity codes 0..{last} inclusive, "
                f"digit 3 meaning any multiplicity >=3, arbitrary additional "
                f"universal vertices, all fields and all induced restrictions."
            )
    return " ".join(parts) or "No completed parameter cases."


def split_search():
    """
    C is a clique, I independent. All faces using <=2 vertices of I form
    B = simplex(C) * skel_1(I), contractible when C is nonempty. A face
    using a triple T of I must take its C-part from D_T = union_{t in T}
    simplex(N(t) intersect C). Four vertices of I never form a face.

    Modulo B, chains split by the EXACT triple T: deleting a member of T
    gives zero. Each summand is the augmented complex of D_T shifted by 3.
    This works after every restriction. If C is empty, X is a 2-skeleton:
    its only possible nonzero nonnegative reduced homology is in degree 2,
    and then four independent vertices give h=3.

    Thus a gap is already witnessed with exactly three independent vertices:
    restricting to its contributing triple preserves the class and cannot
    increase h. Within C, repeated incidence types do not change the nerve
    of D_T or its minimal nonfaces (a minimal obstruction never repeats a
    type). This is a symbolic search over ALL split graphs, in particular
    arbitrary-order point/line incidence split graphs.
    """
    global split_done
    for support in range(256):
        tick()
        types = [t for t in range(8) if support & (1 << t)]
        if types:
            neighborhoods = [
                sum(1 << j for j, t in enumerate(types) if t & (1 << i))
                for i in range(3)
            ]
            full = (1 << len(types)) - 1
            ok = [any(not (a & ~n) for n in neighborhoods)
                  for a in range(full + 1)]
            h = max(
                (a.bit_count() + 2 for a in range(1, full + 1)
                 if not ok[a] and all(ok[a ^ b] for b in bits(a))),
                default=0,
            )
            # Nerve of the nonempty simplices covering D_T. When all are
            # empty, D_T={empty}, with reduced homology in degree -1.
            levels = [[] for _ in range(4)]
            for a in range(8):
                if any(not (a & ~t) for t in types):
                    levels[a.bit_count()].append(a)
            top = highest(levels)
            if top and top[0] + 3 >= h:
                labels = [(0, t) for t in types] + [(1, i) for i in range(3)]

                def adjacent(u, v):
                    if u[0] == v[0]:
                        return u[0] == 0
                    c, leaf = (u, v) if u[0] == 0 else (v, u)
                    return bool(c[1] & (1 << leaf[1]))

                return (make_graph(labels, adjacent), h, top[0] + 3, top[1],
                        top[2], {"family": "split", "clique_types": types})
        split_done = support
    return None


def subtree_types(n, edges):
    adj = [0] * n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    out = []
    for s in range(1, (1 << n) - 1):
        reach = s & -s
        while True:
            nxt = reach
            for b in bits(reach):
                nxt |= s & adj[b.bit_length() - 1]
            if nxt == reach:
                break
            reach = nxt
        if reach == s:
            out.append(s)
    return out


@lru_cache(maxsize=4096)
def layer_top(active, constraints):
    levels = [[] for _ in range(active.bit_count() + 1)]
    for s in submasks(active):
        tick()
        if any((s & outside).bit_count() <= budget
               for outside, budget in constraints):
            levels[s.bit_count()].append(s)
    return highest(levels)


def tree_search(name, n, edges):
    """
    A vertex is a nonempty subtree of the given tree, with arbitrary copies;
    intersection means adjacency. These graphs are chordal. Pairwise
    intersecting subtrees share a node, so a face has <=2 vertices outside
    some node-bag. Full-tree vertices are universal and can be omitted:
    restrictions containing one are cones, and it is in no minimal nonface.

    A minimal nonface uses at most three copies per type: deleting one of
    four equal copies cannot make any previously failing bag succeed.

    To compute Leray, use augmented oriented chains. For each nonempty
    type in a restriction choose a vertex e and replace the other vertex
    basis vectors v by v-e. Exterior powers give invertible integral basis
    changes *within each count profile*, so they restrict to face chains.
    The boundary deletes e with the usual sign and kills each v-e. Fix
    the chosen difference factors, r_i of type i. The remaining chains
    are exactly a shifted augmented simplicial complex on the active
    types: S is allowed iff counts r_i + 1_{i in S} fit a bag with two
    exceptions. Put the fixed factors first to see the degree shift sum r_i.

    If any r_i >= 3, every feasible bag contains i, so this layer is void
    or a cone. Every other layer occurs already at demand d_i=r_i+1 for
    active types (zero otherwise). Larger orders merely repeat layers.
    If a restriction has a gap, its contributing layer also gives a gap
    on the graph of its exact demand, since h is monotone under restriction.
    Thus testing demands in {0,1,2,3} is exact for unbounded multiplicities,
    not extrapolation. Numeric code prefixes are downward closed.
    """
    types = subtree_types(n, edges)
    m = len(types)
    bags = [sum(1 << i for i, s in enumerate(types) if s & (1 << j))
            for j in range(n)]
    units = [1 << (2 * i) for i in range(m)]
    run = [name, types, -1]
    tree_runs.append(run)
    helly = bytearray(1 << (2 * m))
    layer_top.cache_clear()

    for code in range(len(helly)):
        tick()
        active = twice = thrice = inherited = 0
        for i, unit in enumerate(units):
            count = (code >> (2 * i)) & 3
            if count:
                active |= 1 << i
                inherited = max(inherited, helly[code - unit])
                if count >= 2:
                    twice |= 1 << i
                if count == 3:
                    thrice |= 1 << i

        shift = twice.bit_count() + thrice.bit_count()
        size = active.bit_count() + shift
        constraints = []
        whole_face = False
        for bag in bags:
            outside = active & ~bag
            budget = 2 - (twice & outside).bit_count() - (thrice & outside).bit_count()
            if budget >= 0:
                constraints.append((outside, budget))
                if outside.bit_count() <= budget:
                    whole_face = True

        # h(parent)=0 here means the parent is a simplex: all triples
        # are faces. If every parent is a simplex, a failing set is minimal.
        h = inherited if inherited or whole_face else size - 1
        helly[code] = h
        if not whole_face and constraints:
            sometimes_out = 0
            dim_bound = -1
            for out, budget in constraints:
                sometimes_out |= out
                dim_bound = max(dim_bound, active.bit_count() - out.bit_count()
                                + min(budget, out.bit_count()) - 1)
            if sometimes_out == active and dim_bound + shift >= h:
                key = tuple(sorted(set(constraints)))
                top = layer_top(active, key)
                if top and top[0] + shift >= h:
                    labels = []
                    for i, s in enumerate(types):
                        labels.extend([s] * ((code >> (2 * i)) & 3))
                    info = {"family": name, "host_edges": edges,
                            "vertex_subtree_masks": labels}
                    return (make_graph(labels, lambda a, b: bool(a & b)),
                            h, top[0] + shift, top[1], top[2], info)
        run[2] = code
    return None


def make_graph(labels, adjacent):
    adj = [0] * len(labels)
    for i, a in enumerate(labels):
        for j in range(i):
            if adjacent(a, labels[j]):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def direct_rank(rows, cols, p):
    """Independent modular elimination on the explicit relative boundary."""
    index = {s: i for i, s in enumerate(rows)}
    pivots = {}
    stored = 0
    for s in cols:
        tick()
        if p == 2:
            x = 0
            for b in bits(s):
                i = index.get(s ^ b)
                if i is not None:
                    x |= 1 << i
            while x:
                tick()
                j = x.bit_length() - 1
                if j not in pivots:
                    pivots[j] = x
                    break
                x ^= pivots[j]
        else:
            v = {}
            for pos, b in enumerate(bits(s)):
                i = index.get(s ^ b)
                if i is not None:
                    v[i] = 1 if not pos % 2 else p - 1
            while v:
                tick()
                j = min(v)
                a = v[j]
                if j not in pivots:
                    stored += len(v)
                    if stored > 4_000_000:
                        raise MemoryError("independent modular rank storage limit")
                    inv = pow(a, -1, p)
                    pivots[j] = {i: w * inv % p for i, w in v.items()}
                    break
                for i, w in pivots[j].items():
                    t = (v.get(i, 0) - a * w) % p
                    if t:
                        v[i] = t
                    else:
                        v.pop(i, None)
    return len(pivots)


def verify(candidate):
    adj, predicted_h, degree, p, lower_beta, info = candidate
    n = len(adj)
    full = (1 << n) - 1

    # Check chordality by finding a perfect elimination order independently.
    rem = full
    while rem:
        tick()
        for b in bits(rem):
            nb = rem & adj[b.bit_length() - 1]
            if all(not ((nb ^ c) & ~adj[c.bit_length() - 1]) for c in bits(nb)):
                rem ^= b
                break
        else:
            raise ArithmeticError("candidate is not chordal")

    # Direct maximum clique recurrence, unrelated to the host bags or nerve.
    # In a non-cone tree candidate, every difference factor is outside at
    # least one feasible bag, each charged at most twice: n <= m+2*host_size.
    if n > 18:
        raise ArithmeticError("verification size bound violated")
    omega = bytearray(full + 1)
    face = bytearray(full + 1)
    face[0] = 1
    h = 0
    for s in range(1, full + 1):
        tick()
        b = s & -s
        rest = s ^ b
        omega[s] = max(omega[rest], 1 + omega[rest & adj[b.bit_length() - 1]])
        k = s.bit_count()
        if k - omega[s] <= 2:
            face[s] = 1
        elif all(face[s ^ c] for c in bits(s)):
            h = max(h, k - 1)
    if h != predicted_h or degree < h:
        raise ArithmeticError("independent Helly check failed")

    # Quotient by the closed star of vertex 0, a nonempty cone. The relative
    # chains compute reduced homology and have an explicit basis of non-star
    # faces; dropping a boundary term in the star means setting it to zero.
    levels = {k: [] for k in (degree, degree + 1, degree + 2)}
    for s in range(0, full + 1, 2):
        tick()
        k = s.bit_count()
        if k in levels and face[s] and not face[s | 1]:
            levels[k].append(s)
    mid = levels[degree + 1]
    beta = (len(mid) - direct_rank(levels[degree], mid, p)
            - direct_rank(mid, levels[degree + 2], p))
    if beta < lower_beta or beta <= 0:
        raise ArithmeticError("independent reduced homology check failed")
    info.update(vertices=list(range(n)),
                edges=[[i, j] for i in range(n) for j in range(i)
                       if adj[i] & (1 << j)],
                induced_vertices=list(range(n)), field=f"F_{p}",
                helly_dimension=h, homology_degree=degree, betti_number=beta)
    return info


def main():
    global DEADLINE
    candidate = None
    timed_out = False
    try:
        try:
            candidate = split_search()
            if candidate is None:
                for name, n, edges in [
                    ("path 0-1-2", 3, [(0, 1), (1, 2)]),
                    ("path 0-1-2-3", 4, [(0, 1), (1, 2), (2, 3)]),
                    ("claw centered at 0 on nodes 0..3", 4,
                     [(0, 1), (0, 2), (0, 3)]),
                ]:
                    candidate = tree_search(name, n, edges)
                    if candidate is not None:
                        break
        except Deadline:
            timed_out = True

        if candidate is not None:
            DEADLINE = START + 880
            witness = verify(candidate)
            return {"status": "counterexample",
                    "checked": coverage() + " Additionally verified the explicit witness.",
                    "witness": witness,
                    "note": "The indicated induced complex has nonzero reduced homology in degree at least its graph's Helly dimension."}

        note = ("The search deadline was reached; only completed prefixes are reported."
                if timed_out else
                "Equality holds throughout the reported families, without deciding the question for other chordal graphs.")
        return {"status": "none_found", "checked": coverage(), "witness": None,
                "note": note}
    except Deadline:
        return {"status": "error", "checked": coverage(), "witness": None,
                "note": "Independent verification did not finish before its deadline."}
    except Exception as exc:
        return {"status": "error", "checked": coverage(), "witness": None,
                "note": f"Computation stopped with {type(exc).__name__}: {exc}."}


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
