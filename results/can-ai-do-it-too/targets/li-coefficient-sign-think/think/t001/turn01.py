import json
from math import lcm


def certify_cpet(A, B, d, K):
    n = A + B + 4

    # Order the vertices as: B-arm from its tip, four-vertex core
    # (hub and short arms), A-arm toward its tip. Blocks are connected
    # whenever no partial sum cuts at B+1, B+2, or B+3.
    #
    # Arrange a proposed type's parts on a circle of circumference n.
    # If every rotation from a part boundary fails, then from EVERY
    # boundary one can jump forward B+1, B+2, or B+3 to another boundary.
    # Start at the end of a largest part and make d jumps. The endpoint
    # is between 1 and K places BEHIND the start, strictly inside that
    # part if its size exceeds K. This contradicts it being a boundary.
    assert 1 <= n - d * (B + 3) <= n - d * (B + 1) <= K

    # Now every part is at most K. Reserve one part r != 3.
    # Bundle equal parts of size i into packets of mass M; at most M-i
    # mass of that size remains unpacked. There are enough whole packets
    # to fill the B-arm exactly, without using the reserved part.
    assert n % 3 != 0
    M = lcm(*range(1, K + 1))
    max_unpacked = sum(M - i for i in range(1, K + 1))
    assert B % M == 0 and n - K - max_unpacked >= B

    # If r=1 or 2, use the corresponding whole short arm. If r>=4,
    # use the core and r-4 vertices of the A-arm. In either case,
    # after filling the B-arm the remaining vertices form one path.
    assert A + 4 >= K


def coefficient(legs):
    # Evaluate X from proper colorings at (1-t, -1-t, 2t), modulo t^2.
    # Here e2=-1, e3=-2t, and all other positive-degree e_j vanish.
    # For odd n=2k+3, half the linear term is (-1)^(k+1) times the target.
    n = 1 + sum(legs)
    assert n >= 3 and n % 2 == 1
    k = (n - 3) // 2

    def sign(j):
        return -1 if j % 2 else 1

    b = sum((length + 1) // 2 for length in legs)  # odd-depth vertices
    a = n - b

    # Factor (-1)^b out of the half-linear term. The two colorings
    # omitting color 3 then contribute b-a.
    total = b - a

    # If v alone has color 3, the two colorings of any odd component
    # of T-v cancel. If all components are even, the 2^deg(v) choices
    # contribute equally, with residual sign (-1)^depth(v).
    if all(length % 2 == 0 for length in legs):
        total += 2 ** len(legs)  # v is the hub
    for length in legs:
        # Eligible depths are length, length-2, ... > 0.
        # The tip has degree 1; every other eligible vertex has degree 2.
        eligible = (length + 1) // 2
        total += sign(length) * (2 + 4 * (eligible - 1))

    return sign(b + k + 1) * total


def main():
    d = 4  # The construction works for every even d >= 2.
    K = 2 * d + 1
    B = K * lcm(*range(1, K + 1))
    A = (d - 1) * (B + 3)
    legs = (A, B, 2, 1)
    n = 1 + sum(legs)

    certify_cpet(A, B, d, K)
    c = coefficient(legs)
    leaf_neighbors = legs.count(1)
    assert c == 2 * (A - B) + 1

    print(json.dumps({
        "violates": c >= 0 and leaf_neighbors < 2,
        "parameters": f"d={d}, n={n}",
        "value": f"CPET; coefficient={c}; hub leaf neighbors={leaf_neighbors}",
        "construction": f"Take four disjoint paths of edge lengths {legs} "
                        "and identify one endpoint of each into a single hub."
    }))


if __name__ == "__main__":
    main()
