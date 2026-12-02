import json


def max_total_avoiding_60():
    """Largest total of a multiset of 2,3,4,5 with no subset summing to 60."""
    sizes = (2, 3, 4, 5)
    goal = 1 << 60

    def visit(i, sums, total):
        if i == len(sizes):
            return total
        d = sizes[i]
        best = total
        # Bit j records an attainable sum j. Since d divides 60, this
        # loop terminates; once 60 is attainable, more copies cannot undo it.
        while not (sums & goal):
            best = max(best, visit(i + 1, sums, total))
            sums |= sums << d
            total += d
        return best

    return visit(0, 1, 0)


def certify_cpet(b):
    assert b >= 60 and b % 60 == 0
    a = b + 3
    n = a + b + 4

    # It suffices to realize types without 1s: merge the 1s into another
    # part, then peel leaves from its connected block to recover them.
    # The all-1 type is immediate.

    # Fuse the hub and the two short arms into a connected weight-4 site.
    # An ordered type tiles the resulting weighted path if its partial sums
    # avoid F; the reverse order works if they avoid the reflected set.
    F = {b + 1, b + 2, b + 3}
    reflected = {n - x for x in F}
    window = F | reflected
    assert F.isdisjoint(reflected) and max(window) - min(window) == 5

    # Case 1: parts >= 6 total at least 11. The smaller parts can bookend
    # the order in two groups of weight <= b: take a maximal prefix fitting
    # b; if anything is left, that prefix weighs at least b-4.
    assert n - 11 == 2 * b - 4
    # All cuts in the window are then between large parts, hence at least
    # 6 apart. At most one hits the window, so one orientation avoids F.

    # Case 2: parts >= 6 total at most 10. Reserve a largest part h for
    # the hub, and put a 2 on the length-2 arm if available. All remaining
    # parts are in {2,3,4,5}. Their total R is at most a+b: either h >= 4,
    # or h = 3 and a 2 exists, since n is neither even nor divisible by 3.
    assert n % 2 == 1 and n % 3 != 0
    # Also R >= n-10-2. Extract b/60 disjoint packets of weight 60.
    # Even just before the last extraction the remaining total exceeds
    # the exact maximum that could avoid such a packet.
    last_packet_lower_bound = n - 10 - 2 - (b - 60)
    assert last_packet_lower_bound > max_total_avoiding_60()
    # The packets fill the b-arm; the other R-b vertices fit on the a-arm.
    # Cut these path blocks from the tips. What remains is connected, of size h.


def coefficient(legs):
    # Set x=(1,-1-z,z,0,...) modulo z^2. Then e1=0, e2=-1-z, e3=-z,
    # and higher e's vanish. In odd degree n, [z]X therefore isolates
    # exactly (-1)^((n-1)/2) times the requested elementary coefficient.
    def mul(p, q):
        return p[0] * q[0], p[0] * q[1] + p[1] * q[0]

    colors = ((1, 0), (-1, -1), (0, 1))
    hub = list(colors)
    for length in legs:
        # f[i] is the path coloring sum conditional on parent color i.
        f = [(1, 0)] * 3
        for _ in range(length):
            terms = list(map(mul, colors, f))
            s, t = map(sum, zip(*terms))
            f = [(s - u, t - v) for u, v in terms]
        hub = list(map(mul, hub, f))

    n = 1 + sum(legs)
    return (-1) ** ((n - 1) // 2) * sum(v for _, v in hub)


b = 60
legs = (b + 3, b, 2, 1)
n = 1 + sum(legs)
certify_cpet(b)
c = coefficient(legs)
assert c == 3 + 2 * sum(d if d % 2 else -d for d in legs)

print(json.dumps({
    "violates": c >= 0 and legs.count(1) < 2,
    "parameters": f"b={b}, n={n}, k={(n - 3) // 2}",
    "value": str(c),
    "construction": f"Start with one hub. For each L in {legs}, attach a "
                    "path of L edges at the hub using L fresh vertices."
}))
