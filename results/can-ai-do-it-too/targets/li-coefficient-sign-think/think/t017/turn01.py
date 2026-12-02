import json
from itertools import product
from math import gcd


def legs(t):
    b = 60 * t + 12
    return (b + 3, b, 2, 1)


def core_fits(M, counts, size):
    c = (0,) + counts + (0,)
    # Exactly the possible (number of ones, number of twos) that
    # can be placed as whole blocks on the legs of lengths 2 and 1.
    for ones, twos in ((0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1)):
        if ones > c[1] or twos > c[2]:
            continue
        w = ones + 2 * twos
        total = size - w
        bits = 1
        for j in range(1, M + 1):
            used = ones if j == 1 else twos if j == 2 else 0
            for _ in range(c[j] - used):
                bits |= bits << j

        # A subset of load (total-d)/2 gives two loads differing by d.
        for d in range(max(0, 7 - M - w), min(total, M - 1 + w) + 1):
            z = total - d
            if z % 2 == 0 and (bits >> (z // 2)) & 1:
                return True
    return False


def certify_cpet():
    # Pack all nonhub blocks from the leg tips inward; the unused
    # prefixes and the hub then form one connected block. We can
    # reserve a largest part M at the hub: replacing a detached M
    # by the old hub size only reduces the load on its leg.
    #
    # The long-leg loads sum to n-M-w. The larger must fit a and
    # the smaller b, giving precisely 7-M-w <= d <= M-1+w.
    #
    # Why b=12 mod 60? Take b even so the longer leg is odd.
    # All threes exclude n=0 mod 3. For n=2 mod 3, a five and an
    # even number of threes give d divisible by 6, not in [2,4].
    # Thus 3 divides b. Fours and a single three must fill b exactly,
    # forcing 4 to divide b. Start at b=12 and preserve these residues
    # and the residue modulo 5 (the all-fives type would also fail).
    #
    # For M>=6 take w=0. Assign the remaining parts, largest first,
    # to the lighter long-leg load. Once a part <M is used, d<M and
    # stays so. If all parts equal M, odd n leaves an even number
    # after reserving M, so d=0. The lower bound is automatic for
    # M>=7; for M=6 the remaining total is odd, so d>=1.
    n0 = 1 + sum(legs(0))
    period = sum(legs(1)) - sum(legs(0))

    # For M<=5 trim each nonhub multiplicity >=6 to 6 or 7, keeping
    # its parity. Every deleted pair can later go one on each long
    # leg: neither d nor w changes. Thus a packing of the core with
    # the required discrepancy certifies the original partition.
    for M in range(1, 6):
        for counts in product(range(8), repeat=M):
            size = sum(j * c for j, c in enumerate(counts, 1))
            g = period
            for j, c in enumerate(counts, 1):
                if c >= 6:
                    g = gcd(g, 2 * j)

            # An actual n is M+size plus deleted pair weights 2*j,
            # and n=n0 mod period. This filter never skips a real core.
            if (n0 - M - size) % g == 0 and not core_fits(M, counts, size):
                raise ArithmeticError(f"Uncertified core: M={M}, counts={counts}")
    return True


def coefficient(arms):
    n = 1 + sum(arms)
    k = (n - 3) // 2
    # In Theorem 4.1 a cut set with q cuts contributes
    # (-1)^k (-2)^q |B| for its unique odd block B, provided |B|>=3.
    # Mark x in B to count |B|. Root at x: cuts may be any subset
    # of the m edges whose far side has even size. Their weights sum
    # to (-1)^m before the common (-1)^k. Exclude singleton B by
    # subtracting (-1)^m * 2^deg(x) if all incident edges are eligible.
    m_hub = sum(L // 2 for L in arms)
    odd = sum(L % 2 for L in arms)

    # Moving the mark across an edge flips eligibility of just that
    # edge (n is odd). Relative to the hub, signs alternate on a leg.
    signed_sum = 1 - odd
    if odd == 0:
        signed_sum -= 2 ** len(arms)
    for L in arms:
        # All incident edges are eligible precisely at distances
        # L, L-2, ... >0: one leaf and (L-1)//2 degree-two vertices.
        sign = -1 if L % 2 else 1
        signed_sum -= sign * (2 + 4 * ((L - 1) // 2))
    return -signed_sum if (k + m_hub) % 2 else signed_sum


t = 10**6
arms = legs(t)
n = 1 + sum(arms)
cpet = certify_cpet()
value = coefficient(arms)
print(json.dumps({
    "violates": cpet and n % 2 == 1 and arms.count(1) < 2 and value >= 0,
    "parameters": f"t={t}, n={n}",
    "value": str(value),
    "construction": (
        f"Take one hub and attach four otherwise disjoint paths of edge "
        f"lengths {arms}, each with one endpoint at the hub. No other edges."
    ),
}))
