import json
from math import gcd


def core_obstruction(N, b, width):
    # Lay out the b-arm, then the connected hub group of 'width' vertices,
    # then the a-arm. An ordering of parts gives connected blocks if no
    # prefix sum cuts strictly inside the hub group, i.e. in [lo, hi].
    lo, hi = b + 1, b + width - 1
    A, B = N - 2 * lo, N - 2 * hi
    if not 0 < B <= A < 6:
        raise ValueError("outside the near-balanced regime")

    # All parts here are >= 3. If every ordering fails, put the k parts
    # around a circle. From each boundary there must be another boundary
    # at clockwise distance in [lo, hi], or starting there would succeed.
    # These windows are disjoint (hi-lo < 3), so their targets permute
    # the boundaries in cyclic order: each is h parts ahead. Averaging
    # gives lo <= h*N/k <= hi. Since N/k >= 3 and A < 6, this forces
    # k odd and h=(k-1)/2, independently of the ordering.
    #
    # Thus even the h smallest and the h largest parts must sum into
    # [lo, hi]. With median q their sums are h*q-down and h*q+up.
    # Substituting N=k*q+up-down gives q+D <= A and q-D >= B,
    # where D=up+down. Only constantly many statistics remain.
    for q in range(3, A + 1):
        cap = min(A - q, q - B)
        for down in range(cap + 1):
            for up in range(cap - down + 1):
                k, rem = divmod(N + down - up, q)
                if (rem == 0 and k >= 3 and k % 2 == 1
                        and down <= (k // 2) * (q - 3)):
                    return k, q, down, up
    return None


def coefficient(arms):
    n = 1 + sum(arms)
    k = (n - 3) // 2

    # In Thm 4.1, mark one vertex v in the unique odd block to supply
    # its size as weight. Root at v. The admissible cuts are subsets of
    # the E edges whose away-side subtree is even: exactly these cuts
    # leave every non-root block even. Summing (-2)^number_of_cuts
    # gives (-1)^E, with the additional global sign (-1)^k.
    # Exclude a singleton root block: when all incident edges are
    # eligible, forcing them cut subtracts 2^deg(v) times the same sign.
    hub_sign = (-1) ** ((k + sum(L // 2 for L in arms)) % 2)

    # Moving the root across one edge flips eligibility for that edge
    # alone, hence flips the sign. Sum relative to the hub's sign.
    odd_arms = sum(L % 2 for L in arms)
    total = 1 - odd_arms
    if odd_arms == 0:
        total -= 2 ** len(arms)
    for L in arms:
        # All incident edges are eligible exactly at even distance from
        # the tip: the tip has degree 1, the other such vertices degree 2.
        singleton_weight = 2 + 4 * ((L - 1) // 2)
        total -= (-1) ** (L % 2) * singleton_weight
    return hub_sign * total


def certify(t):
    b = 60 * t + 12
    arms = (b + 3, b, 2, 1)
    n = 1 + sum(arms)

    # No ones or twos: keep both short arms with the hub (width 4).
    # Exactly one one and no twos: detach the 1-arm (width 3 remains).
    for N, width in ((n, 4), (n - 1, 3)):
        obstruction = core_obstruction(N, b, width)
        if obstruction is not None:
            raise ArithmeticError(f"unresolved core at N={N}: {obstruction}")

    # A two or two ones: detach the 2-arm as the specified block(s).
    # Only the cut position b+1 is forbidden in the remaining layout.
    # If every cyclic start fails, translation by b+1 preserves the set
    # of part boundaries modulo n-2. Coprimality forces every position
    # to be a boundary. That remaining type is all ones, realized directly.
    if gcd(b + 1, n - 2) != 1:
        raise ArithmeticError("single forbidden cut not certified")

    return n, arms.count(1), coefficient(arms)


parameters = (0, 10**9)
results = [certify(t) for t in parameters]
print(json.dumps({
    "violates": all(n % 2 == 1 and leaves < 2 and c >= 0
                    for n, leaves, c in results),
    "parameters": "t=" + " and t=".join(map(str, parameters)),
    "value": "; ".join(
        f"n={n}: missing types=0, hub leaf neighbors={leaves}, "
        f"[e_(3,2^{(n-3)//2})]X_T={c}" for n, leaves, c in results
    ),
    "construction": "Take four disjoint paths on 60*t+15, 60*t+12, 2, "
                    "and 1 vertices. Join one endpoint of each path to "
                    "one new common hub. Add no other edges."
}))
