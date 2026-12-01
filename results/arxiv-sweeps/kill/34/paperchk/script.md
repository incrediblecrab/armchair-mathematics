```python
# Conjecture 5.5. Weak k-booleanness is a pattern avoidance condition.
#
# Definition 5.2. A permutation w ∈ Sn or positive braid word β ∈ Brn+ is called weak k-boolean
# if there exists a reduced word for w (resp. β) which only uses each elementary transposition
# s1 , ..., sn−1 (resp. σ1 , ..., σn−1 ) at most k times. A weak 1-boolean permutation is called boolean.
#
# Lemma 5.4. Let w be weak k-boolean, k ≥ 2, and let w′ be a subpattern of w defined by deleting
# a single letter m from w. Then w′ is weak (2k − 2)-boolean.
#
# From the proof of Lemma 5.4:
# “We implicitly label a crossing
# between a strand occupying column i and one in column i + 1 by the transposition si .”

import json
from functools import lru_cache

PAPER_STATEMENT = "Weak k-booleanness is a pattern avoidance condition."

WITNESS = """{
    "k": 3,
    "w": [5, 6, 4, 3, 7, 11, 10, 9, 8, 2, 1],
    "reduced_word": [10, 9, 10, 4, 5, 1, 2, 3, 4, 5, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5, 6, 7, 8, 9, 6, 7, 1, 2, 8, 3],
    "delete_position": 5,
    "deleted_pattern": [5, 6, 4, 3, 10, 9, 8, 7, 2, 1]
}"""


def inversions(p):
    return sum(x > y for i, x in enumerate(p) for y in p[i + 1:])


@lru_cache(maxsize=None)
def bounded_sort(p, budget):
    # Reversing a reduced word sorts p, removing one inversion at every swap.
    if not any(a > b for a, b in zip(p, p[1:])):
        return True
    for i, left in enumerate(budget):
        if left and p[i] > p[i + 1]:
            q = p[:i] + (p[i + 1], p[i]) + p[i + 2:]
            remaining = budget[:i] + (left - 1,) + budget[i + 1:]
            if bounded_sort(q, remaining):
                return True
    return False


def decide(data):
    w, k, word = data["w"], data["k"], data["reduced_word"]
    n = len(w)
    product = list(range(1, n + 1))
    if sorted(w) != product:
        return False, "The claimed w is not a permutation."

    uses = [0] * (n - 1)
    for s in word:
        if not 1 <= s < n:
            return False, "The supplied word contains an invalid generator."
        product[s - 1], product[s] = product[s], product[s - 1]
        uses[s - 1] += 1
    if product != w or len(word) != inversions(w):
        return False, "The supplied word is not a reduced expression for w."
    if any(count > k for count in uses):
        return False, "The supplied word exceeds the claimed generator bound."

    pos = data["delete_position"]
    if not 1 <= pos <= n:
        return False, "The deletion position is outside the permutation."
    sub = w[:pos - 1] + w[pos:]
    rank = {x: i for i, x in enumerate(sorted(sub), 1)}
    pattern = tuple(rank[x] for x in sub)
    if pattern != tuple(data["deleted_pattern"]):
        return False, "The standardized deletion differs from the claimed pattern."

    length = inversions(pattern)
    generators = len(pattern) - 1
    capacity = k * generators
    premise = (
        f"The supplied reduced word for w has length {len(word)} and uses "
        f"each generator at most {k} times."
    )
    if length > capacity:
        return True, (
            f"{premise} Deleting position {pos} gives a pattern with {length} "
            f"inversions, exceeding the {generators} * {k} = {capacity} swaps "
            f"allowed, so weak {k}-booleanness is not closed under taking patterns."
        )

    if bounded_sort(pattern, (k,) * generators):
        return False, f"The standardized deletion is also weak {k}-boolean."
    return True, (
        f"{premise} Exhausting all budget-respecting descent swaps proves that "
        f"its deletion is not weak {k}-boolean, violating closure under patterns."
    )


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT, "reason": reason}))
```
