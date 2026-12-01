```python
from time import monotonic

START = monotonic()
DEADLINE = START + 790  # Reserve a separate verification budget.
HARD_DEADLINE = START + 878

import json
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from math import gcd


class TimeUp(Exception):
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


@lru_cache(maxsize=200)
def factors(n):
    ans = []
    d = 2
    while d * d <= n:
        tick()
        while n % d == 0:
            tick()
            ans.append(d)
            n //= d
        d += 1
    if n > 1:
        ans.append(n)
    return tuple(ans)


# Tables have order at most 200, identity 0, and one byte per entry.
# Comprehensions over a row have at most 200 iterations.
class Group:
    def __init__(self, rows):
        self.T = tuple(rows)
        self.n = n = len(self.T)
        self.full = (1 << n) - 1
        self.powers = []
        self.color = []
        self.inv = []
        self.bucket = {}
        self.plan = None
        for x, row in enumerate(self.T):
            tick()
            self.inv.append(row.index(0))
            mask = 1
            u = 0
            for order in range(1, n + 1):
                tick()
                u = row[u]
                if u == 0:
                    break
                mask |= 1 << u
            else:
                raise ArithmeticError("invalid element order")
            self.powers.append(mask)
            c = (order, sum(row[y] == self.T[y][x] for y in range(n)))
            self.color.append(c)
            self.bucket.setdefault(c, []).append(x)
        self.cyclic_masks = set(self.powers)
        self.cyclic = self.full in self.cyclic_masks
        self.sig = tuple(sorted(self.color))

    def make_plan(self):
        if self.plan is not None:
            return self.plan
        plan, gens, elements = [], [], [0]
        while len(elements) < self.n:
            tick()
            old = set(elements)
            g = min((x for x in range(self.n) if x not in old),
                    key=lambda x: (len(self.bucket[self.color[x]]),
                                   -self.color[x][0], x))
            gens.append(g)
            known = old.copy()
            tree, rel = [], []
            # List iteration visits appended elements as well.
            for x in elements:
                tick()
                for j, s in enumerate(gens):
                    if x in old and j + 1 < len(gens):
                        continue
                    z = self.T[x][s]
                    edge = (x, j, z)
                    if z in known:
                        rel.append(edge)
                    else:
                        known.add(z)
                        elements.append(z)
                        tree.append(edge)
            plan.append((g, tree, rel))
        self.plan = plan
        return plan


def isos(A, B):
    """Stream bijective homomorphisms; store only one generator-image path."""
    if A.sig != B.sig:
        return
    plan = A.make_plan()

    def visit(i, f, used, images):
        tick()
        if i == len(plan):
            yield bytes(f)
            return
        g, tree, rel = plan[i]
        for y in B.bucket[A.color[g]]:
            tick()
            if used & (1 << y):
                continue
            ys = images + (y,)
            h, occupied = f.copy(), used
            for x, j, z in tree:
                tick()
                v = B.T[h[x]][ys[j]]
                if occupied & (1 << v) or A.color[z] != B.color[v]:
                    break
                h[z] = v
                occupied |= 1 << v
            else:
                for x, j, z in rel:
                    tick()
                    if B.T[h[x]][ys[j]] != h[z]:
                        break
                else:
                    yield from visit(i + 1, h, occupied, ys)

    f = bytearray([255]) * A.n
    f[0] = 0
    yield from visit(0, f, 1, ())


def aut_upto(G, cap):
    k = 0
    for _ in isos(G, G):
        tick()
        k += 1
        if k == cap:
            break
    if not k:
        raise ArithmeticError("missing identity automorphism")
    return k


@lru_cache(maxsize=16)
def cyclic(n):
    rows = []
    for i in range(n):
        tick()
        rows.append(bytes((i + j) % n for j in range(n)))
    return Group(rows)


@lru_cache(maxsize=3)
def perfect_seed(n):
    # The nontrivial perfect groups through order 200 (small perfect group
    # classification) are PSL(2,5), SL(2,5), and PSL(2,7). All other
    # nontrivial groups have a prime cyclic quotient via their abelianization.
    q = 7 if n == 168 else 5
    projective = n != 120

    def norm(a):
        return min(a, tuple(-x % q for x in a)) if projective else a

    identity = norm((1, 0, 0, 1))
    matrices = [identity]
    for a in range(q):
        for b in range(q):
            for c in range(q):
                tick()
                for d in range(q):
                    v = (a, b, c, d)
                    if (a*d - b*c) % q == 1 and norm(v) == v and v != identity:
                        matrices.append(v)
    if len(matrices) != n:
        raise ArithmeticError("wrong perfect seed order")
    index = {v: i for i, v in enumerate(matrices)}
    rows = []
    for a, b, c, d in matrices:
        tick()
        rows.append(bytes(index[norm(((a*x + b*z) % q, (a*y + b*w) % q,
                                      (c*x + d*z) % q, (c*y + d*w) % q))]
                          for x, y, z, w in matrices))
    return Group(rows)


def action_powers(alpha, p):
    powers = [bytes(range(len(alpha)))]
    for _ in range(p):
        tick()
        powers.append(bytes(alpha[x] for x in powers[-1]))
    return powers


def extension(K, p, powers, t):
    # Normal form a*u^i, with conjugation by u equal to alpha and u^p=t.
    m, T = K.n, K.T
    rows = []
    for i in range(p):
        tick()
        for a in range(m):
            tick()
            ordinary = bytes(T[a][v] for v in powers[i])
            carry = bytes(T[v][t] for v in ordinary)
            row = bytearray()
            for j in range(p):
                tick()
                offset = ((i + j) % p) * m
                block = ordinary if i + j < p else carry
                row.extend(offset + v for v in block)
            rows.append(bytes(row))
    return Group(rows)


def cyclic_kernel_extensions(K, p):
    # K is the standard additive cyclic table. Changing the lift of the
    # quotient generator adds a multiple of 1+r+...+r^(p-1) to t.
    m = K.n
    for r in range(1, m):
        tick()
        if pow(r, p, m) != 1:
            continue
        d = gcd(m, sum(pow(r, i, m) for i in range(p)))
        powers = None
        for t in range(d):
            tick()
            if (r - 1) * t % m:
                continue
            if r == 1 and gcd(gcd(m, p), t) == 1:
                continue  # Cyclic by the two abelian presentation relations.
            if powers is None:
                powers = action_powers(bytes(r*x % m for x in range(m)), p)
            yield extension(K, p, powers, t)


def general_extensions(K, p):
    T, m = K.T, K.n
    gens = tuple(stage[0] for stage in K.make_plan())
    for alpha in isos(K, K):
        tick()
        images = tuple(alpha[g] for g in gens)
        # Replacing u by h*u composes alpha with conjugation by h.
        for h in range(1, m):
            tick()
            if tuple(T[T[h][v]][K.inv[h]] for v in images) < images:
                break
        else:
            powers = action_powers(alpha, p)
            for t in range(m):
                tick()
                if alpha[t] != t:
                    continue
                if all(T[t][g] == T[powers[p][g]][t] for g in gens):
                    yield extension(K, p, powers, t)


def raw_groups(n, target):
    yield cyclic(n)
    if n in (60, 120, 168):
        yield perfect_seed(n)
    for p in sorted(set(factors(n))):
        tick()
        if n == p:
            continue
        for K in representatives(n // p, target):
            tick()
            if K is None:
                yield None
            elif K.cyclic:
                yield from cyclic_kernel_extensions(K, p)
            else:
                # The cyclic subgroups of ANY final group already contribute
                # target. This particular noncyclic subgroup contributes extra,
                # even if it is not normal in the final group.
                cap = (5 * target + 1) // 2
                if aut_upto(K, cap) == cap:
                    yield None
                else:
                    yield from general_extensions(K, p)


def representatives(n, target):
    # Eviction can cause repeat work, never exclusion. No isomorphism
    # catalogue or list of automorphisms is required for completeness.
    recent = deque(maxlen=32)
    for G in raw_groups(n, target):
        tick()
        if G is None:
            yield None
            continue
        for A in recent:
            tick()
            if A.sig == G.sig and (A.T == G.T or next(isos(A, G), None) is not None):
                break
        else:
            recent.append(G)
            yield G


def proper_noncyclic(G, H=1, start=1, gens=()):
    # Canonical augmentation: x must be the least newly acquired element.
    # For any desired subgroup, repeatedly choosing its least missing element
    # gives its unique path, without identifying conjugate subgroups.
    for x in range(start, G.n):
        tick()
        bit = 1 << x
        if H & bit or G.powers[x] & (bit - 1) & ~H:
            continue
        gs = gens + (x,)
        queue = list(bits(H))
        K = H
        canonical = True
        for a in queue:
            tick()
            for s in ((x,) if H & (1 << a) else gs):
                b = G.T[a][s]
                if not K & (1 << b):
                    if b < x:
                        canonical = False
                        break
                    K |= 1 << b
                    queue.append(b)
            if not canonical:
                break
        if canonical and K != G.full:
            if K not in G.cyclic_masks:
                yield K
            yield from proper_noncyclic(G, K, x + 1, gs)


def restricted(G, mask):
    elements = list(bits(mask))
    index = {a: i for i, a in enumerate(elements)}
    rows = []
    for a in elements:
        tick()
        rows.append(bytes(index[G.T[a][b]] for b in elements))
    return Group(rows)


def small_sum(G):
    # Each cyclic subgroup contributes exactly its number of generators.
    # These generators partition G, including the identity.
    if G.cyclic:
        return G.n
    cap = (5 * G.n + 1) // 2
    extra = aut_upto(G, cap)
    if extra >= cap:
        return None
    for mask in proper_noncyclic(G):
        tick()
        extra += aut_upto(restricted(G, mask), cap - extra)
        if extra >= cap:
            return None
    return G.n + extra


def refutes(s, n):
    # Strict reading: [1,7/2), k >= 1, and all three isolated listed
    # numbers are allowed. A finite search cannot itself certify a limit
    # of pairwise distinct values; it seeks a witness against the equality.
    if not (n <= s and 2*s < 7*n) or s in (n, 2*n, 3*n):
        return False
    delta = 3*n - s
    if delta <= 0:
        return True
    q, rem = divmod(n, delta)
    return not (rem == 0 and q >= 2 and (q & (q - 1)) == 0)


# Independent verifier: takes ONLY the proposed multiplication table.
# It uses a different subgroup traversal and a different automorphism count.
def verify(T):
    n = len(T)
    universe = set(range(n))
    if not n or list(T[0]) != list(range(n)):
        raise ValueError("invalid identity")
    for a, row in enumerate(T):
        tick()
        if len(row) != n or set(row) != universe or row[0] != a:
            raise ValueError("invalid group row")
    for a in range(n):
        tick()
        if {row[a] for row in T} != universe:
            raise ValueError("invalid group column")
        for b in range(n):
            tick()
            if any(T[T[a][b]][c] != T[a][T[b][c]] for c in range(n)):
                raise ValueError("nonassociative table")

    order = []
    for a in range(n):
        tick()
        z = a
        k = 1
        while z:
            tick()
            z = T[z][a]
            k += 1
        order.append(k)

    def direct_aut(elements):
        freq = Counter(order[x] for x in elements)
        priority = sorted(elements, key=lambda x: (freq[order[x]], -order[x], x))

        def count(f, used):
            tick()
            if len(f) == len(elements):
                return 1
            x = next(a for a in priority if a not in f)
            result = 0
            for y in elements:
                tick()
                if y in used or order[x] != order[y]:
                    continue
                h, taken, queue = f.copy(), used.copy(), []

                def bind(a, b):
                    if a in h:
                        return h[a] == b
                    if b in taken or order[a] != order[b]:
                        return False
                    h[a] = b
                    taken.add(b)
                    queue.append((a, b))
                    return True

                bind(x, y)
                valid = True
                for a, b in queue:
                    tick()
                    for c, d in tuple(h.items()):
                        tick()
                        if not (bind(T[a][c], T[b][d]) and
                                bind(T[c][a], T[d][b])):
                            valid = False
                            break
                    if not valid:
                        break
                if valid:
                    result += count(h, taken)
            return result

        return count({0: 0}, {0})

    def successor(H):
        # NextClosure with the natural ordering on individual elements.
        for j in range(n - 1, 0, -1):
            tick()
            b = 1 << j
            if H & b:
                continue
            seed = (H & (b - 1)) | b
            generators = tuple(bits(seed))
            queue = list(generators)
            closure = seed
            valid = True
            for a in queue:
                tick()
                for g in generators:
                    z = T[a][g]
                    if not closure & (1 << z):
                        if z < j:
                            valid = False
                            break
                        closure |= 1 << z
                        queue.append(z)
                if not valid:
                    break
            if valid:
                return closure
        return None

    H, total = 1, 0
    while H is not None:
        tick()
        total += direct_aut(tuple(bits(H)))
        prev, H = H, successor(H)
    if prev != (1 << n) - 1:
        raise ArithmeticError("incomplete verification traversal")

    value = Fraction(total, n)
    if not (1 <= value < Fraction(7, 2)) or value in (1, 2, 3):
        raise ArithmeticError("verified value is not a refutation")
    # In lowest terms 3 - 1/d has denominator d, which must divide n.
    d = 2
    while d <= n:
        tick()
        if value == 3 - Fraction(1, d):
            raise ArithmeticError("verified value is a listed family member")
        d *= 2
    return total, value


def main():
    global DEADLINE
    finished = []
    active = None
    tested = pruned = 0
    verifying = False

    def result(status, note, witness=None):
        checked = ("All finite groups of each completed order in "
                   + json.dumps(finished, separators=(",", ":")))
        if active is not None:
            checked += (f"; at order {active}, the first {tested + pruned} completed "
                        f"terminal events of this script's deterministic traversal "
                        f"({tested} retained tables settled, {pruned} extension "
                        "subtrees excluded by the noncyclic-kernel bound)")
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        # Fewer prime factors means shallower extension towers. In particular
        # expensive small 2-groups do not block the search above order 100.
        orders = sorted(range(1, 201), key=lambda n: (len(factors(n)), n))
        for n in orders:
            tick()
            active, tested, pruned = n, 0, 0
            for G in representatives(n, n):
                tick()
                if G is None:
                    pruned += 1
                    continue
                s = small_sum(G)
                if s is not None and refutes(s, n):
                    verifying = True
                    DEADLINE = HARD_DEADLINE
                    total, value = verify(G.T)
                    if total != s:
                        raise ArithmeticError("independent sums disagree")
                    table = []
                    for row in G.T:
                        tick()
                        table.append(list(row))
                    tested += 1
                    return result("counterexample",
                                  "Independent enumeration on the supplied table confirms an unlisted value.",
                                  {"order": n, "identity": 0, "table": table,
                                   "sum_aut": total, "f": str(value)})
                tested += 1
            finished.append(n)
            active = None
        return result("none_found", "No group in the completed range refutes the equality.")
    except TimeUp:
        if verifying:
            return result("error", "Independent verification timed out before the candidate could be certified.")
        return result("none_found", "The search time budget expired without a counterexample in the settled range.")
    except Exception as exc:
        return result("error", f"Computation stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
