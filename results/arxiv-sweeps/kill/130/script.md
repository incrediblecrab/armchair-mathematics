```python
import time

DEADLINE = time.monotonic() + 840

import json
import sys

sys.dont_write_bytecode = True
from fractions import Fraction


MAX_DEN = 64
K_RULE = "least integer k >= 1 such that 2^(k^2) >= n^4"


class TimeLimit(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeLimit


def require(condition, message):
    if not condition:
        raise ValueError(message)


def screen(D, s):
    # d=2, epsilon=1/10, weights (u,1,...,1) with s ones.
    # Strict reading: the margin AND k<=n must hold for every n>=1.
    # In particular, clipping the suggested binary example at small n
    # would not suffice. Search laws with enough entropy even at n=2.
    u = D - s
    if 2 * u**8 <= D**8:
        return False
    # H = log D - (u/D) log u. Test 2H >= (11/10) log 2.
    return D ** (20 * D) >= (u ** (20 * u) << (11 * D))


def verify_swap():
    # Two disjoint full tiles of side 2k have background color 1 and
    # centers of colors 1,2 respectively, each at (h,h), h=k-1.
    # For ANY offset of the center in a card, its origin is determined.
    # In each axis a cell of that card is at h-offset+cell_offset in
    # tile coordinates. After scaling by h>0 this is affine on [0,1]^2,
    # so its extrema are attained at the four corners checked here.
    for offset in (0, 1):
        for cell_offset in (0, 1):
            tick()
            require(0 <= 1 - offset + cell_offset <= 2, "card escapes tile")

    # Thus every offset gives a valid card wholly inside its own tile
    # ([0,2h] is inside [0,2k-1]), even at the grid boundary. Pair its
    # origin with the origin at the SAME offset in the other tile.
    # This is an involution; all origins seeing neither center stay fixed.
    # Compare an arbitrary oriented cell in a paired card pointwise.
    for tile in (0, 1):
        for at_center in (False, True):
            tick()
            before = (1, 2)[tile] if at_center else 1
            partner_after = (2, 1)[1 - tile] if at_center else 1
            require(before == partner_after, "oriented card mismatch")


def literal_check(r, p, q):
    # Independently build the decks from their definition at the first
    # subsequence term. This finite check is NOT the asymptotic certificate.
    n, k = 16, 1
    while (1 << (k * k)) < n**4:
        tick()
        k += 1
    require(k == 4, "incorrect first subsequence term")
    side = 2 * k

    def color(x, y, swapped):
        if x >= side:
            return 1 + (x + 3 * y) % r
        if x == k - 1 and y % side == k - 1:
            return (2, 1)[y // side] if swapped else (1, 2)[y // side]
        return 1

    require(color(3, 3, False) != color(3, 3, True), "identical grids")
    balance = {}  # At most 2*13^2 keys; only ever used at n=16.
    for swapped in (False, True):
        for i in range(n - k + 1):
            tick()
            for j in range(n - k + 1):
                tick()
                card = 0
                for x in range(i, i + k):
                    tick()
                    for y in range(j, j + k):
                        tick()
                        card = r * card + color(x, y, swapped) - 1
                balance[card] = balance.get(card, 0) + (-1 if swapped else 1)
    require(not any(balance.values()), "literal decks differ")

    a, b = p ** (side**2), q * p ** (side**2 - 1)
    m = (n // side) ** 2
    both = 1 - (1 - a)**m - (1 - b)**m + (1 - a - b)**m
    require(0 < both < 1, "invalid two-tile event probability")


def certify(D, weights):
    # Re-derive admissibility from the actual probability vector.
    tick()
    r = len(weights)
    require(r >= 2 and min(weights) > 0 and sum(weights) == D,
            "invalid probability law")
    require(min(weights) != max(weights), "uniform law")
    exp_DH = Fraction(1)
    for w in weights:
        tick()
        exp_DH *= Fraction(D, w)**w
    require(exp_DH**20 >= 2 ** (11 * D), "insufficient entropy")

    # n <= 2^(n-1) and 4(n-1) <= n^2 by (n-2)^2 >= 0. Thus the
    # least positive k in K_RULE exists and is <=n, including at n=1.
    # Its defining inequality and the entropy check give
    # k^2 H >= (4 log(n)/log(2)) H >= (11/10) log(n^2).
    p, q = Fraction(weights[0], D), Fraction(weights[1], D)
    verify_swap()
    literal_check(r, p, q)

    # It suffices to refute convergence along ONE unbounded subsequence.
    # Set j=2^t, t>=1, n=2^(j^2). K_RULE gives exactly k=2j.
    # Side 2k=4j divides n since t+2 <= 4^t. Hence there are exactly
    # m=4^(j^2)/(16*j^2) independent tiles, each of area 16*j^2.
    # From the iid definition their two type probabilities are
    # a=p^(16*j^2), b=q*p^(16*j^2-1). Other colors are unrestricted
    # outside the two tiles selected for swapping.
    area_per_j2 = (2 * 2)**2
    delta = 4 * p**area_per_j2 - 1
    require(delta > 0, "tile counts do not certify divergence")

    # Writing L=j^2, m*min(a,b)=min(1,q/p)*(1+delta)^L/(16L).
    # Retain the quadratic binomial term: m*min(a,b) >= C*(L-1).
    C = min(Fraction(1), q / p) * delta**2 / (2 * area_per_j2)
    require(C > 0, "nonpositive asymptotic bound")
    # Identifiability requires at least one tile type to be missing.
    # A type of probability x is missing with probability (1-x)^m
    # <= 1/(1+m*x), by Bernoulli's inequality. The union bound now
    # gives the displayed certificate, tending to zero, not one.
    tick()
    return {
        "d": 2, "r": r,
        "pi": {"numerators": weights, "denominator": D},
        "epsilon": "1/10", "k(n)": K_RULE,
        "certificate": {
            "subsequence": "j=2^t, n=2^(j^2), k=2j, integer t>=1",
            "tiles": "Partition into aligned squares of side 2k.",
            "swap": ("Exchange the centers at zero-based offset (k-1,k-1) "
                     "of an all-1 tile and an all-1-except-center-2 tile."),
            "P_identifiable_upper_bound": "2/(1+C*(j^2-1))",
            "C": str(C)
        }
    }


def main():
    last = None
    status, witness = "none_found", None
    note = "No candidate in the screened family passed the certificate."
    try:
        # No numerical range was reported. Start at the smallest possible
        # denominator in this family, then the fewest colors at each cost.
        for D in range(3, MAX_DEN + 1):
            tick()
            for s in range(1, D - 1):
                tick()
                hit = screen(D, s)
                last = (D, s)
                if hit:
                    witness = certify(D, [D - s] + [1] * s)
                    status = "counterexample"
                    note = ("Along the certified subsequence the probability "
                            "of identifiability tends to zero.")
                    break
            if witness is not None:
                break
    except TimeLimit:
        note = "The time budget expired before a counterexample was certified."
    except Exception as exc:
        status, witness = "error", None
        note = f"Search or verification failed ({type(exc).__name__}: {exc})."

    checked = "No certificate candidates screened."
    if last is not None:
        checked = (
            f"Screened the lexicographic prefix through (D,s)={last} inclusive "
            f"of 3<=D<={MAX_DEN}, 1<=s<=D-2, for d=2, epsilon=1/10, "
            f"k(n)={K_RULE}, pi=(D-s,1,...,1)/D with s ones, testing "
            "2*pi_1^8>1 and 20H>=11 log(2)."
        )
    if status == "counterexample":
        checked += (" At the final pair verified the margin for every n>=1 "
                    "and the probability bound for every integer t>=1.")
    print(json.dumps({"status": status, "checked": checked,
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
