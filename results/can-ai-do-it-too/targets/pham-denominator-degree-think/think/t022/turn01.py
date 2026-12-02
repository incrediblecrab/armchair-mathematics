import json
from functools import lru_cache

from sympy import Poly, symbols

x = symbols("x")
ZERO, ONE, X = (Poly(v, x, domain="ZZ") for v in (0, 1, x))


def tile_stats(word):
    # For a root starting at index s of a periodic word of total length m,
    # original row j has height m+s-1-c[j]. The root length is m-1+b[s-1].
    # A reverse move makes the removed height the new length and increases
    # every surviving height by 1. Thus the next cost must be <= last+2,
    # initially with last=c[s-1]. Equal costs give the same predecessor.
    #
    # At any fixed depth d, eligible costs advance by at most 2d, so eligible
    # original heights are m-O(d). Newly created rows have height <= d and
    # cannot be played as m tends to infinity. This computes the limit exactly.
    costs = tuple(i - int(ch == "B") for i, ch in enumerate(word, 1))
    exit_cost = costs[-1]

    @lru_cache(None)
    def paths(remaining, last):
        # All local paths (including empty), and those that play the exit.
        all_paths, hit_exit = ONE, ZERO
        for j, c in enumerate(remaining):
            if c > last + 2:
                break
            if j and remaining[j - 1] == c:
                continue
            a, b = paths(remaining[:j] + remaining[j + 1:], c)
            all_paths += X * a
            hit_exit += X * (a if c == exit_cost else b)
        return all_paths, hit_exit

    # Each offset is a recurrent phase. Just before offset zero is a B
    # at index zero, of cost -1.
    phases = [paths(costs[i:], costs[i - 1] if i else -1)
              for i in range(len(costs))]
    return (phases[0],
            sum((a for a, _ in phases), ZERO),
            sum((b for _, b in phases), ZERO))


(entry, hit), a_u, b_u = tile_stats("WWBBB")
entry_v, a_v, b_v = tile_stats("WWWBB")
assert entry_v == (entry, hit)

# Any moves to the right of a tile form one contiguous nonempty path
# immediately after its unique exit: after returning left, the remaining
# costs are <=3 and cannot reach 6. Conversely any such right path can
# be inserted after the exit in a local path that hits it.
#
# Hence the nonempty continuation F at a tile entry satisfies
# F = entry-1 + hit*F_next. Both tile types have the same entry and hit,
# and hit has zero constant term, so F = (entry-1)/(1-hit) at every tile.
common_den = ONE - hit


def reduced_series(n):
    local = (n - 1) * a_u + a_v
    exits = (n - 1) * b_u + b_v
    # The unpruned sum over phases is local + exits*F. Paths whose first
    # move follows the recurrent cycle contribute x times that same sum.
    # Removing them leaves exactly the paths counted by the level statistic.
    num = (ONE - X) * (local * common_den + exits * (entry - ONE))
    g = num.gcd(common_den)
    p, q = num.exquo(g), common_den.exquo(g)
    if q.nth(0) < 0:
        p, q = -p, -q
    assert q.nth(0) == 1 and p.nth(0) == 5 * n
    return p, q


n = 10**6
p, q = reduced_series(n)
assert reduced_series(2)[1] == q
degree = int(q.degree())
print(json.dumps({
    "violates": degree != 5 * n,
    "parameters": f"n={n}, |P|={5*n}",
    "value": f"reduced denominator degree={degree}; H_P=({p.as_expr()})/({q.as_expr()})",
    "construction": f"Cyclic word: concatenate {n-1} copies of WWBBB and one copy of WWWBB."
}))
