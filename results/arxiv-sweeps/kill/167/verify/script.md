```python
import json
import re
from collections import Counter, deque

WITNESS = r'''{"G": "<x,y | x^3=1, y^5=1>", "S": ["x^1", "x^2", "y^1", "y^4"], "n": 8, "radii": [14, 16, 18], "ball_sizes": [576071, 3271239, 18575943]}'''


def check(w):
    m = re.fullmatch(
        r"<([a-z]+),([a-z]+)\s*\|\s*\1\^([1-9][0-9]*)=1,\s*\2\^([1-9][0-9]*)=1>",
        w["G"],
    )
    if not m or m[1] == m[2]:
        return False, "The presentation is not a free product of the cyclic form checked here."

    orders = {m[1]: int(m[3]), m[2]: int(m[4])}
    steps = {name: set() for name in orders}
    for letter in w["S"]:
        term = re.fullmatch(r"([a-z]+)\^(-?[0-9]+)", letter)
        if not term or term[1] not in orders:
            return False, "A listed generator is not a power of a declared generator."
        name = term[1]
        steps[name].add(int(term[2]) % orders[name])

    costs = []
    for name, order in orders.items():
        moves = steps[name]
        if {(-s) % order for s in moves} != moves:
            return False, "The listed generating set is not symmetric."

        dist = {0: 0}
        queue = deque([0])
        while queue:
            u = queue.popleft()
            for s in moves:
                v = (u + s) % order
                if v not in dist:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        if len(dist) != order:
            return False, f"The listed powers of {name} do not generate its cyclic factor."
        costs.append(Counter(d for residue, d in dist.items() if residue != 0))

    # Reduced forms are alternating lists of nonzero residues from the two
    # factors. Appending a letter merges it with a same-factor tail and drops
    # a zero sum. These actions satisfy both relators, and each reduced list
    # sends the empty list to itself as a list of residues, proving uniqueness.
    #
    # There are q distinct blocks of one cost-one syllable from each factor,
    # in fixed factor order. Concatenations stay reduced, so for r >= 4,
    # |B_r| >= q^floor(r/2) >= 2^(r/4) whenever q >= 2.
    q = costs[0][1] * costs[1][1]
    if q < 2:
        return False, "One cyclic factor is trivial or both have order two, so growth is at most linear."

    n = w["n"]
    if type(n) is not int or n < 1:
        return False, "The concavity test requires a positive integer index."
    radii = [2 * n - 2, 2 * n, 2 * n + 2]
    limit = radii[-1]

    # Merging syllables cannot increase the sum of factor distances, and
    # spelling each reduced syllable by a shortest factor word attains it.
    # Thus end[i][r] counts exact-length r forms ending in factor i; its
    # index-zero entry allows an empty prefix before the first syllable.
    end = [[1] + [0] * limit for _ in costs]
    balls = [1]
    for r in range(1, limit + 1):
        for i, histogram in enumerate(costs):
            end[i][r] = sum(
                count * end[1 - i][r - d]
                for d, count in histogram.items() if d <= r
            )
        balls.append(balls[-1] + end[0][r] + end[1][r])

    sizes = [balls[r] for r in radii]
    if w["radii"] != radii or w["ball_sizes"] != sizes:
        return False, f"The witness disagrees with the computed radii {radii} or ball sizes {sizes}."

    lo, mid, hi = sizes
    refutes = mid * mid < lo * hi
    op = "<" if refutes else ">="
    return refutes, (
        f"The symmetric set generates an exponential-growth group, and at n={n} "
        f"the ball sizes satisfy {mid}^2 {op} {lo} * {hi}."
    )


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
