```python
import json
import time
from itertools import combinations, groupby, permutations, product


def graphs():
    # Four vertices is the smallest possible order, and K=3 forces a tournament.
    pairs = list(combinations(range(4), 2))
    for mask in range(1 << len(pairs)):
        arcs = [(v, u) if mask & (1 << i) else (u, v)
                for i, (u, v) in enumerate(pairs)]
        yield f"n=4 mask={mask}", 4, arcs
    yield "cyclic T5", 5, [(u, (u + d) % 5) for u in range(5) for d in (1, 2)]


def has_path(outgoing, incoming, word):
    def extend(v, used, i):
        if i == len(word):
            return True
        neighbors = outgoing[v] if word[i] == "+" else incoming[v]
        return any(extend(u, used | {u}, i + 1) for u in neighbors - used)

    return any(extend(v, {v}, 0) for v in range(len(outgoing)))


def verify(witness):
    n, K, k = witness["n"], witness["K"], witness["k"]
    word = witness["word"]
    if not (n > 0 and 3 <= k <= K and len(word) == k):
        return False
    if set(word) - {"+", "-"} or len(list(groupby(word))) < 3:
        return False

    arcs = {tuple(edge) for edge in witness["arcs"]}
    if len(arcs) != len(witness["arcs"]):
        return False
    for u, v in arcs:
        if not (0 <= u < n and 0 <= v < n) or u == v or (v, u) in arcs:
            return False

    vertices = range(n)
    for u in vertices:
        leaving = sum((u, x) in arcs for x in vertices)
        for v in vertices:
            entering = sum((x, v) in arcs for x in vertices)
            if u == v and leaving + entering < K:
                return False
            if u != v and (u, v) not in arcs and leaving + entering < K - 1:
                return False

    for p in permutations(vertices, k + 1):
        if all(((u, v) if sign == "+" else (v, u)) in arcs
               for u, v, sign in zip(p, p[1:], word)):
            return False
    return True


def search():
    deadline = time.monotonic() + 850
    order = ("n=4 tournament masks 0..63 (bit i reverses the smaller-to-larger "
             "arc of the zero-indexed i-th lexicographic pair), then cyclic T5 "
             "(steps 1,2 modulo 5); within each graph, increasing K=k from 3 "
             "to n-1 satisfying both degree bounds, then all words with at least "
             "three blocks in lexicographic order with + before -")
    checked = "No eligible graph/word pair completed."

    def result(status, note, witness=None):
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        for label, n, arcs in graphs():
            outgoing = [set() for _ in range(n)]
            incoming = [set() for _ in range(n)]
            for u, v in arcs:
                outgoing[u].add(v)
                incoming[v].add(u)

            # A counterexample at K >= k remains one at K=k.
            for k in range(3, n):
                if any(len(outgoing[v]) + len(incoming[v]) < k for v in range(n)):
                    break
                if any(len(outgoing[u]) + len(incoming[v]) < k - 1
                       for u in range(n) for v in range(n)
                       if u != v and v not in outgoing[u]):
                    break
                for letters in product("+-", repeat=k):
                    if time.monotonic() >= deadline:
                        return result("none_found", "The wall-time guard stopped the search.")
                    word = "".join(letters)
                    if sum(a != b for a, b in zip(word, word[1:])) < 2:
                        continue
                    present = has_path(outgoing, incoming, word)
                    checked = f"{order}; through {label}, K=k={k}, word={word} inclusive."
                    if not present:
                        witness = dict(n=n, K=k, k=k, word=word, arcs=arcs)
                        if not verify(witness):
                            return result("error", "Independent verification rejected the candidate.")
                        return result("counterexample", "Independent verification confirmed both degree bounds and found no tuple realizing the word.", witness)
        return result("none_found", "The specified search range was exhausted.")
    except Exception as exc:
        return result("error", f"The search stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(search()))
```
