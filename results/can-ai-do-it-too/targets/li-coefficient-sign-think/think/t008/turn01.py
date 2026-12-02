import json


def certify_orders(N, b, h, max_parts):
    # Lay the vertices out as: b-arm, central group of h+1, a-arm.
    # An ordering of the parts gives connected blocks if no partial sum
    # falls in [L,U]: then one block contains the entire central group.
    L, U = b + 1, b + h

    # Suppose EVERY ordering hits [L,U]. In any cyclic ordering, from
    # each boundary x there must be a boundary in x+[L,U] modulo N.
    # Parts are >= h, so these translated intervals are disjoint and
    # cyclically ordered. Each contains exactly one boundary. The map
    # to that boundary is therefore a cyclic shift by k block positions.
    #
    # Summing the p forward distances gives p*L <= k*N <= p*U.
    # Since p*(U-L) < N, k is unique, even across different orderings.
    # Thus EVERY k-part subset must sum into [L,U]: any subset can be
    # placed consecutively. It suffices to check the most balanced type
    # at each p: transferring a unit from a largest to a smallest part
    # until balanced increases (weakly) the minimum k-sum and decreases
    # the maximum k-sum.
    for p in range(1, max_parts + 1):
        k = (p * L + N - 1) // N
        if k * N > p * U:
            continue
        q, r = divmod(N, p)  # p-r parts of q, r parts of q+1
        smallest = k * q + max(0, k - (p - r))
        largest = k * q + min(k, r)
        if L <= smallest and largest <= U:
            raise ArithmeticError(
                f"Window certificate fails: N={N}, h={h}, p={p}, "
                f"k={k}, subset-sum extremes=({smallest},{largest})"
            )


def certify_cpet(a, b):
    n = a + b + 4

    # If there is a 2 or at least two 1s, use it/them on the 2-arm.
    # Center + leaf is the remaining central group. If the rest are all
    # 1s, just take singletons; otherwise there are at most N-1 parts.
    N = n - 2
    certify_orders(N, b, 1, N - 1)

    # Exactly one 1 and no 2: put the singleton on the 1-arm.
    # Center + 2-arm must stay together; remaining parts are >= 3.
    N = n - 1
    certify_orders(N, b, 2, N // 3)

    # No 1 or 2: keep the center and both short arms together.
    certify_orders(n, b, 3, n // 3)


def coefficient(arms):
    # By the brick weights in Theorem 2.3, a cut set F with one odd
    # component of size s >= 3 and all others even contributes
    # (-1)^k * (-2)^|F| * s, where k=(n-3)/2. Mark a vertex v in the
    # odd component to account for s.
    #
    # Root at v. Eligible edges have even far-side size. Exactly the
    # subsets of eligible edges leave all nonroot components even.
    # If there are E eligible edges, summing gives sign (-1)^(k+E).
    # Subtract the root-singleton cases: these are possible iff every
    # incident edge is eligible, and forcing all deg(v) cuts multiplies
    # that signed sum by 2^deg(v).
    odd_count = sum(t % 2 for t in arms)
    if odd_count != 2:
        raise ValueError("This arm formula requires exactly two odd arms")

    # At the center E=sum(floor(t/2))=k. Moving the root across one
    # edge flips eligibility only there, so signs alternate by distance.
    signed_vertices = 1 - odd_count
    singleton_correction = 0
    for t in arms:
        # All incident edges are eligible exactly at positive distances
        # of parity t on this arm: the leaf and (t-1)//2 internal vertices.
        sign = -1 if t % 2 else 1
        singleton_correction += sign * (2 + 4 * ((t - 1) // 2))
    return signed_vertices - singleton_correction


def certificate(m):
    # On the tight boundary a=b+3, choose b even for the favorable sign.
    # b=1 mod 3 misses all 3s (the central group needs 4 vertices).
    # b=2 mod 3 misses one 5 and the rest 3s (the center needs >= 4+2).
    # b=2 mod 4 misses one 3 and the rest 4s: the central 4 leaves
    # the b-arm to be filled exactly, impossible with those parts.
    b = 12 * m
    a = b + 3
    arms = (a, b, 2, 1)
    n = 1 + sum(arms)
    certify_cpet(a, b)
    c = coefficient(arms)
    return {
        "violates": n % 2 == 1 and c >= 0 and arms.count(1) < 2,
        "parameters": f"m={m}, n={n}, k={(n - 3) // 2}",
        "value": str(c),
        "construction": (
            f"Identify one endpoint of each of four otherwise disjoint "
            f"paths of {a}, {b}, 2, and 1 edges to form a single center."
        ),
    }


if __name__ == "__main__":
    small = certificate(1)
    if not small["violates"] or small["value"] != "7":
        raise ArithmeticError("31-vertex certificate mismatch")
    print(json.dumps(certificate(5000)))
