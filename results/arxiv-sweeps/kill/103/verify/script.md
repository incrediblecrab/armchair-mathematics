```python
import json
from itertools import combinations, permutations

WITNESS = '{"c": 7, "r": 1, "p": 3, "steps": [1, 2, 4], "encoding": "Singleton classes {u} for 0 <= u < c; u -> v iff (v-u) mod c is in steps."}'


def check(w):
    c, r, p = w["c"], w["r"], w["p"]
    if not all(type(x) is int for x in (c, r, p)):
        return False, "The parameters are not all integers."
    n = c * r
    if c < 5 or r < 1 or not 3 <= p <= n - 3:
        return False, "The parameters are outside the conjecture's range."

    encoding = "Singleton classes {u} for 0 <= u < c; u -> v iff (v-u) mod c is in steps."
    if w["encoding"] != encoding or r != 1:
        return False, "The witness does not specify the supported singleton-class graph."

    vertices = range(c)
    steps = set(w["steps"])
    edge = [[(v - u) % c in steps for v in vertices] for u in vertices]

    if any(edge[u][u] for u in vertices):
        return False, "There is an edge within a singleton class."
    if any(edge[u][v] == edge[v][u] for u, v in combinations(vertices, 2)):
        return False, "A pair of distinct vertices does not have exactly one directed edge."
    for u in vertices:
        incoming = sum(edge[v][u] for v in vertices)
        outgoing = sum(edge[u])
        if not 2 * incoming == (c - 1) * r == 2 * outgoing:
            return False, f"Vertex {u} does not have the required degrees."

    def spanning_cycle(part):
        # Every cyclic ordering can be rotated to start at part[0].
        for tail in permutations(part[1:]):
            order = (part[0],) + tail
            if all(edge[order[i - 1]][v] for i, v in enumerate(order)):
                return order
        return None

    for part in combinations(vertices, p):
        first = spanning_cycle(part)
        if first is not None:
            second = spanning_cycle(tuple(v for v in vertices if v not in part))
            if second is not None:
                return False, f"The directed cycles {first} and {second} form a valid partition."

    return True, f"All hypotheses hold, but no partition of sizes {p} and {n - p} has a spanning directed cycle in each part."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
