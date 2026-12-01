```python
import json
from itertools import groupby, permutations, product
from math import isqrt

WITNESS = '{"n": 2, "all_vertices_by_least_rotation": ["01"]}'


def flip(word, i):
    bit = "1" if word[i] == "0" else "0"
    return word[:i] + bit + word[i + 1:]


def run_sums(word):
    lengths = [sum(1 for _ in run) for _, run in groupby(word)]
    return tuple(a + b for a, b in zip(lengths[::2], lengths[1::2]))


def check(witness):
    n = witness["n"]
    if type(n) is not int or n < 2 or any(n % d == 0 for d in range(2, isqrt(n) + 1)):
        return False, "The supplied dimension is not prime."

    classes = {}
    for bits in product("01", repeat=n):
        word = "".join(bits)
        if "0" not in word or "1" not in word:
            continue
        least = min(word[i:] + word[:i] for i in range(n))
        classes.setdefault(least, []).append(word)

    if sorted(classes) != sorted(witness["all_vertices_by_least_rotation"]):
        return False, "The supplied vertex list does not match the reconstructed classes."

    owner = {word: v for v, orbit in classes.items() for word in orbit}
    edges = set()
    for word, v in owner.items():
        for i in range(n):
            other = flip(word, i)
            if other in owner:
                edges.add(frozenset((v, owner[other])))

    chosen = {}
    for v, orbit in classes.items():
        scores = {w: run_sums(w) for w in orbit if w[0] == "1" and w[-1] == "0"}
        minimum = min(scores.values())
        winners = [w for w, score in scores.items() if score == minimum]
        if len(winners) != 1:
            return False, "The run-sum rule did not give a unique representative."
        chosen[winners[0]] = v

    required = set()
    for word, v in chosen.items():
        unpaired = []
        for i, bit in enumerate(word):
            if bit == "0":
                unpaired.append(i)
            elif unpaired:
                unpaired.pop()
        if unpaired:
            other = flip(word, unpaired[0])
            if other in chosen:
                required.add(frozenset((v, chosen[other])))

    if not edges:
        return True, f"Q_{n} has no edges, so it has no Hamilton cycle."

    if len(classes) >= 3:
        first, *others = classes
        for tail in permutations(others):
            order = (first,) + tail
            cycle = {frozenset((order[i - 1], v)) for i, v in enumerate(order)}
            if required <= cycle <= edges:
                return False, "A Hamilton cycle contains every retained chain edge."

    return True, "No cyclic ordering forms a Hamilton cycle containing every retained chain edge."


refutes, reason = check(json.loads(WITNESS))
print(json.dumps({"refutes": refutes, "reason": reason}))
```
