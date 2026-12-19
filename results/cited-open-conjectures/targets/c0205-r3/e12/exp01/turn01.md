```python
from collections import Counter
from itertools import combinations_with_replacement
from math import comb, factorial, prod

def test(a, b, c):
    # Group labeled heavy forests by the two color-class sizes of each
    # component. Isolates are components. No degree or leaf screen is assumed.
    types = [(0, 1), (1, 0)] + [
        (i, j) for i in range(1, a + 1) for j in range(1, b + 1)
        if i + j <= a + b - c + 1
    ]
    types.sort()
    totals = Counter()
    two_each = Counter()

    def process(parts):
        mult = Counter(parts)
        den = prod(factorial(i) * factorial(j) for i, j in parts)
        den *= prod(factorial(v) for v in mult.values())
        labelings, rem = divmod(factorial(a) * factorial(b), den)
        assert not rem
        forests = labelings * prod(
            i**(j-1) * j**(i-1) if i and j else 1 for i, j in parts
        )
        totals["forests"] += forests

        # In a strong half, a nonempty shore X has f(X)>=3. Intersect
        # certifying tight shores at one owner v to get one tight shore C.
        # It is not a singleton (high degree >=4). If v uniquely supplies r
        # certified external heads, 3 <= f(C-v) <= 3-r+1. Thus capacity is
        # ONE, and C-v is tight when r=1. The reverse half is identical.
        #
        # An injective assignment of tree edges to incident endpoints is
        # equivalent to choosing the one unused root: assign each edge to
        # the endpoint farther from that root.
        roots = [1]
        for i, j in parts:
            nxt = [0] * (len(roots) + 1)
            for x, val in enumerate(roots):
                nxt[x] += j * val
                nxt[x+1] += i * val
            roots = nxt

        incident_a = a - mult[(1, 0)]
        incident_b = b - mult[(0, 1)]
        for ra, ways in enumerate(roots):
            if not ways:
                continue
            rb = c - ra
            ua, ub = a - ra, b - rb
            assert ua <= incident_a and ub <= incident_b
            weight = ways * forests
            totals["assignments"] += weight

            # Every inclusion-minimal nonempty tight set (atom) has >=2
            # vertices, none assigned: if it contains an owner, intersect
            # with that owner's certifying shore. Minimality leaves the
            # whole atom, on which the owner still uniquely supplies its
            # head; removing the owner gives a smaller nonempty tight set.
            if (ua and ra < 2) or (ub and rb < 2):
                continue
            totals["after_atom_size"] += weight
            two_each[incident_a, incident_b] += weight

            # With exactly two unused vertices and some assigned vertex,
            # the unused pair is the only possible atom. Every certifying
            # shore contains it. Their union is therefore tight, and covers
            # the whole half. Its boundary is EXACTLY the nonisolated
            # vertices of the opposite color, independent of both matrices
            # and of the bijection of the three matching endpoints.
            if ua and ra == 2 and incident_b != 3:
                continue
            totals["after_A_half"] += weight
            if ub and rb == 2 and incident_a != 3:
                continue
            totals["before_matrix_join"] += weight

    def visit(parts, start, x, y, left):
        if left == 1:
            t = (x, y)
            if t in type_index and type_index[t] >= start:
                process(parts + [t])
            return
        for idx in range(start, len(types)):
            i, j = types[idx]
            if i > x:
                break
            if j <= y and x + y - i - j >= left - 1:
                visit(parts + [(i, j)], idx, x - i, y - j, left - 1)

    type_index = {t: idx for idx, t in enumerate(types)}
    visit([], 0, a, b, c)

    # Independent labeled rooted-forest count: coefficient of z^c in
    # det(zI+L(K_a,b)) = z(z+a+b)(z+b)^(a-1)(z+a)^(b-1).
    poly = [0, 1]
    for v in [a+b] + [b]*(a-1) + [a]*(b-1):
        p = [0]*(len(poly)+1)
        for i, t in enumerate(poly):
            p[i] += v*t
            p[i+1] += t
        poly = p
    assert totals["assignments"] == poly[c]
    keys = ("forests", "assignments", "after_atom_size", "after_A_half",
            "before_matrix_join")
    print((a, b, c), *(totals[k] for k in keys))
    if two_each:
        print("  surviving incidence-size pairs before whole-half test:",
              sorted(two_each))

print("(a,b,c) labeled_forests injective_assignments atom_size A_half both_halves")
for a in (5, 6, 7):
    for c in range(2, a-2):
        test(a, 14-a, c)
```
