```python
import time

DEADLINE = time.monotonic() + 870

import json
from itertools import chain, product
from math import isqrt


class TimeLimit(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeLimit


# Search all unions of nonidentity relation classes on T_q x T_q, for
# every odd prime power q. The two coordinates need not be interchangeable.
# On T_q use I, P, A, AP (identity, antipode, edge, distance two), in that
# order. These are symmetric disjoint relations partitioning all pairs.
# Product relation 4*i+j means relation i in coordinate one, j in two.
#
# The supplied Taylor intersection array gives
# A^2 = k I + l A + m AP, P^2 = I, PA = AP, with
# k=q^3, 2*l=(q+1)(q^2-1), 2*m=(q-1)(q^2+1).
#
# Store integer polynomials by exact Kronecker substitution at BASE.
# Each doubled base structure constant has coefficient 1-norm <= 4.
# A squared product adjacency uses <= 15^2 ordered summands, so each
# quadrupled common-neighbour polynomial has norm <= 3600. Even the
# diameter comparison has norm <= 17*3600+120 (there are 16 classes).
# Thus balanced digits recover every coefficient without ambiguity.
BASE = 1 << 20


def coefficients(n):
    out = []
    while n:
        n, r = divmod(n, BASE)
        if r > BASE // 2:
            n += 1
            r -= BASE
        out.append(r)
    return tuple(out)


def evaluate(p, q):
    n = 0
    for c in reversed(p):
        n = n * q + c
    return n


def multiplication():
    q = BASE
    k, l, m = 2*q**3, (q+1)*(q*q-1), (q-1)*(q*q+1)

    def factor(i, j):
        if i < 2 or j < 2:
            return ((i ^ j, 2),)
        f = (i ^ j) & 1
        return ((f, k), (2 ^ f, l), (3 ^ f, m))

    table = []
    for x in range(16):
        row = []
        for y in range(16):
            left = factor(x // 4, y // 4)
            right = factor(x % 4, y % 4)
            row.append([(4*a+b, u*v) for a, u in left for b, v in right])
        table.append(row)
    return table


def invariants(edges, table):
    # All listed structure constants are positive throughout q >= 3.
    # Therefore this BFS on relation classes gives actual distances from
    # every root, not merely lower bounds from a quotient graph.
    dist = [-1] * 16
    dist[0] = 0
    queue = [0]
    for h in queue:
        for e in edges:
            for t, _ in table[h][e]:
                if dist[t] < 0:
                    dist[t] = dist[h] + 1
                    queue.append(t)
    if -1 in dist or max(dist) < 2:
        return None

    counts = [0] * 16
    for i in edges:
        for j in edges:
            for t, c in table[i][j]:
                counts[t] += c
    # counts[0] is four times the degree, since adjacency is symmetric.
    return dist, counts


def odd_prime_power(n):
    if n < 3 or n % 2 == 0:
        return False
    for p in range(3, isqrt(n) + 1, 2):
        tick()
        if n % p == 0:
            while n % p == 0:
                n //= p
            return n == 1
    return True


def root_bound(p):
    if len(p) < 2:
        return 0
    a = abs(p[-1])
    return 1 + (max(map(abs, p[:-1])) + a - 1) // a


def find_parameter(dist, counts):
    edge = dist.index(1)
    two = dist.index(2)
    l, m = counts[edge], counts[two]
    equations = set()
    for i, d in enumerate(dist):
        if d == 1 and counts[i] != l:
            equations.add(counts[i] - l)
        if d == 2 and counts[i] != m:
            equations.add(counts[i] - m)
    equations = [coefficients(x) for x in sorted(equations)]
    positive = [coefficients(m - 8),
                coefficients(max(dist) * (l + 8) - 2 * counts[0])]
    if not all(positive):
        return None

    if equations:
        # After removing powers of q, an integer root must divide the
        # nonzero constant coefficient. Test all such roots exactly.
        c = min(abs(next(a for a in p if a)) for p in equations)
        candidates = set()
        for d in range(1, isqrt(c) + 1):
            tick()
            if c % d == 0:
                candidates.update((d, c // d))
        candidates = sorted(candidates)
    else:
        # Beyond the Cauchy root bounds both strict signs are constant.
        # One genuine field order represents that entire infinite tail.
        bound = max(map(root_bound, positive))
        tail = 3
        while tail <= bound:
            tail *= 3
        candidates = chain(range(3, bound + 1, 2), (tail,))

    for q in candidates:
        tick()
        if (all(evaluate(p, q) > 0 for p in positive)
                and all(evaluate(p, q) == 0 for p in equations)
                and odd_prime_power(q)):
            return q
    return None


# Independent verifier. Fix endpoints u,v in a single factor and count w
# by (relation(u,w), relation(v,w)), working fibre by fibre rather than
# multiplying relation matrices.
def fibre_counts(q):
    k = q**3
    aligned = (q + 1) * (q*q - 1) // 2
    result = []
    for h in range(4):
        if h < 2:
            tab = {(i, i ^ h): (1 if i < 2 else k) for i in range(4)}
        else:
            c = aligned if h == 2 else k - 1 - aligned
            tab = {(0, h): 1, (1, h ^ 1): 1, (h, 0): 1, (h ^ 1, 1): 1,
                   (2, 2): c, (3, 3): c,
                   (2, 3): k - 1 - c, (3, 2): k - 1 - c}
        result.append(tab)
    return result


def direct_factor(p):
    # Called only for primes 3 and 5. Build the signed graph from triples,
    # including the poles, without using any common-neighbour formula.
    squares = {i*i % p for i in range(1, p)}
    delta = next(i for i in range(1, p) if i not in squares)
    points = list(product(range(p), repeat=3)) + [None]
    n = 2 * len(points)
    rel = [bytearray(n) for _ in range(n)]
    for i, x in enumerate(points):
        tick()
        for j, y in enumerate(points):
            if i == j:
                r = 0
            elif x is None or y is None:
                r = 2
            else:
                a, b, c = x
                u, v, w = y
                d = (a-u)**2 - delta*(b-v)**2
                s = c-w + b*u-a*v
                r = 2 if (4*delta*s*s-d*d) % p in squares else 3
            for sign in (0, 1):
                rel[2*i+sign][2*j] = r ^ sign
                rel[2*i+sign][2*j+1] = r ^ sign ^ 1

    shells = []
    for row in rel:
        tick()
        bits = [0] * 4
        for y, h in enumerate(row):
            bits[h] |= 1 << y
        shells.append(bits)
    expected = fibre_counts(p)
    for x, row in enumerate(rel):
        tick()
        for y, h in enumerate(row):
            for i, bi in enumerate(shells[x]):
                for j, bj in enumerate(shells[y]):
                    if (bi & bj).bit_count() != expected[h].get((i, j), 0):
                        raise ValueError(f"direct factor count disagrees at q={p}")
    return rel


def verify_small_square(rel, edges, dist, counts):
    # Literal BFS and common-neighbour intersections on the 3136-vertex
    # product. The separate factor check covers all ordered endpoint types.
    n = len(rel)
    root_row = [4*i+j for i in rel[0] for j in rel[0]]
    neighbors = {v for v, h in enumerate(root_row) if h in edges}
    reached = [-1] * (n*n)
    reached[0] = 0
    queue = [0]
    expected = [evaluate(coefficients(c), 3) for c in counts]
    for u in queue:
        tick()
        a, b = divmod(u, n)
        common = 0
        for i, left in enumerate(rel[a]):
            for j, right in enumerate(rel[b]):
                if 4*left + right in edges:
                    v = n*i + j
                    common += v in neighbors
                    if reached[v] == -1:
                        reached[v] = reached[u] + 1
                        queue.append(v)
        if 4*common != expected[root_row[u]]:
            raise ValueError("direct product common-neighbour count disagrees")
    if reached != [dist[h] for h in root_row]:
        raise ValueError("direct product BFS disagrees")


def verify(q, edges, dist, counts, small):
    edges = set(edges)
    verify_small_square(small, edges, dist, counts)
    joint = fibre_counts(q)
    cn = [0] * 16
    moves = [set() for _ in range(16)]
    for h, left in enumerate(joint):
        for t, right in enumerate(joint):
            tick()
            target = 4*h+t
            for (i, s), a in left.items():
                for (j, r), b in right.items():
                    if 4*s+r in edges and a*b > 0:
                        source = 4*i+j
                        moves[source].add(target)
                        if source in edges:
                            cn[target] += a*b

    layers = [{0}]
    seen = {0}
    while len(seen) < 16:
        nxt = set.union(*(moves[x] for x in layers[-1])) - seen
        if not nxt:
            raise ValueError("candidate is disconnected")
        layers.append(nxt)
        seen.update(nxt)
    if layers[1] != edges or len(layers) < 3 or 0 in edges:
        raise ValueError("invalid edge or distance-two layer")
    for d, layer in enumerate(layers):
        for h in layer:
            if dist[h] != d or 4*cn[h] != evaluate(coefficients(counts[h]), q):
                raise ValueError("independent parameter calculation disagrees")
    ls = {cn[h] for h in layers[1]}
    ms = {cn[h] for h in layers[2]}
    if len(ls) != 1 or len(ms) != 1:
        raise ValueError("common-neighbour counts are not uniform")
    k, l, m, diameter = cn[0], ls.pop(), ms.pop(), len(layers)-1
    if not (m > 2 and diameter*(l+2) > 2*k):
        raise ValueError("candidate does not refute the stated bound")
    return {
        "family": "Square of the vertex set of the Taylor graph T_q of arXiv:2611.23767v1",
        "q": q,
        "relation_order": ["identity", "antipode", "edge", "distance two"],
        "adjacent_iff_coordinate_relation_pair_in": [list(divmod(i, 4)) for i in sorted(edges)],
        "v": (2*(q**3+1))**2, "k": k, "lambda": l, "mu": m, "diameter": diameter
    }


def main():
    last = -1
    pending = None
    witness = None
    try:
        table = multiplication()
        small = direct_factor(3)
        direct_factor(5)
        for mask in range(1 << 15):
            tick()
            edges = [i for i in range(1, 16) if mask & (1 << (i-1))]
            data = invariants(edges, table)
            if data is not None:
                q = find_parameter(*data)
                if q is not None:
                    pending = (mask, q)
                    witness = verify(q, edges, *data, small)
                    break
            last = mask
        if witness is None:
            status = "none_found"
            note = "No union of these product relations refutes the bound."
        else:
            status = "counterexample"
            note = "The independently verified diameter satisfies D*(lambda+2) > 2*k."
    except TimeLimit:
        status = "none_found" if pending is None else "error"
        note = ("The time limit interrupted the search after the reported prefix."
                if pending is None else "The time limit interrupted candidate verification.")
    except Exception as exc:
        status = "error"
        note = f"The search stopped on {type(exc).__name__}: {exc}."

    prefix = f"0 through {last} inclusive" if last >= 0 else "empty"
    checked = (f"T_q x T_q, all odd prime powers q, completed mask prefix: {prefix}; "
               "bit 4*i+j-1 selects nonidentity product relation (i,j), "
               "where 0,1,2,3 mean identity, antipode, edge, distance two.")
    if pending is not None:
        checked += f" Additional candidate: mask {pending[0]}, q={pending[1]}."
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note)))


if __name__ == "__main__":
    main()
```
