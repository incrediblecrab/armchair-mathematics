import json
from math import gcd


def certify_cpet(a, b, h, packet):
    n = a + b + 4

    # Reserve a largest part x for the hub. Whole parts assigned to an arm
    # are laid consecutively from its tip; all unused vertices stay connected.
    #
    # If x > h, put each remaining part on the lighter of two piles.
    # Their difference stays <= x. Since their sum is n-x, the smaller
    # is <= floor((n-h-1)/2) and the larger is <= floor(n/2).
    if (n - h - 1) // 2 > b or n // 2 > a:
        raise ValueError("Large-part piles are not certified to fit")

    # Now x <= h. For x >= 4 leave both short arms to the hub.
    # For x = 3, n mod 3 != 0 guarantees a 1 or 2 to put on a short arm.
    # For x = 2, put another 2, or two 1s, on the length-2 arm.
    # The all-1 type is immediate. Thus for x >= 2 the mass r placed on
    # short arms satisfies r <= 2 and x+r >= 4.
    if n % 3 == 0 or n < 4:
        raise ValueError("Short-arm allocation is not certified")

    # Among the remaining parts, group equal parts j into packets of
    # packet//j parts. The unpacketed mass of size j is at most packet-j.
    if b % packet or any(packet % j for j in range(1, h + 1)):
        raise ValueError("Invalid packet divisibility")
    max_unpacketed = sum(packet - j for j in range(1, h + 1))
    if n - h - 2 - max_unpacketed < b:
        raise ValueError("Insufficient guaranteed packet mass")

    # Take exactly b//packet packets to fill arm b. All other unplaced
    # parts have total n-x-r-b = a+4-x-r <= a, so they fit on arm a.
    # The remaining connected hub block has exactly the reserved size x.


def coefficient(arms):
    """Evaluate the paper's brick sum by marking a vertex in the odd block."""
    n = 1 + sum(arms)
    if n % 2 == 0:
        raise ValueError("Odd order required")
    k = (n - 3) // 2

    # By Theorem 4.1, cuts C with a unique odd block B of size >= 3
    # contribute (-1)^k (-2)^len(C) |B|. Mark v in B to count |B|.
    # Rooted at v, the eligible cuts are exactly the subsets of the E
    # edges with even descendant-side size. Their signed sum is (-1)^E.
    # Exclude B={v}: this subtracts 2^deg(v) times that sum if every
    # incident branch is even, and subtracts nothing otherwise.
    hub_E = sum(length // 2 for length in arms)
    total = 1
    if all(length % 2 == 0 for length in arms):
        total -= 2 ** len(arms)

    for length in arms:
        # Moving the root across one edge flips the sign: exactly one side
        # of that edge is even. At depth j the singleton correction applies
        # iff length-j is even: one leaf of weight 2, all others of weight 4.
        total -= length % 2
        correction = 2 + 4 * ((length - 1) // 2)
        total -= (-1 if length % 2 else 1) * correction

    return -total if (k + hub_E) % 2 else total


t = 1  # The same certificate works for every integer t >= 0.
g = 6 * t + 3
h = g + 2
packet = 1
for j in range(2, h + 1):
    packet = packet // gcd(packet, j) * j

b = h * packet
a = b + g
arms = (a, b, 2, 1)
certify_cpet(a, b, h, packet)
value = coefficient(arms)

print(json.dumps({
    "violates": len(arms) == 4 and arms.count(1) < 2 and value >= 0,
    "parameters": f"t={t}, gap={g}, n={1 + sum(arms)}",
    "value": str(value),
    "construction": f"Identify one endpoint of each of four otherwise "
                    f"disjoint paths of edge lengths {arms} to a single hub."
}))
