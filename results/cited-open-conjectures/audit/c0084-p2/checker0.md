```python
from functools import cache, reduce
from itertools import combinations

E = (1, 2, 3, 4)
J = (1, 2)
x = (3, 2, 1, 4)
z = (3, 1, 0, 6)
w = (6, 4, -9, 9)


def valid_window(u):
    return (len(u) == 4 and all(isinstance(a, int) for a in u)
            and sum(u) == 10 and len({a % 4 for a in u}) == 4)


def right(u, s):
    if s == 0:
        a, b, c, d = u
        return (d - 4, b, c, a + 4)
    v = list(u)
    v[s - 1], v[s] = v[s], v[s - 1]
    return tuple(v)


@cache
def length(u):
    # Affine inversion count: one contribution per pair of window positions.
    return sum(abs((u[j] - u[i]) // 4) for i, j in combinations(range(4), 2))


@cache
def reduced_word(u):
    if u == E:
        return ()
    for s in range(4):
        v = right(u, s)
        if length(v) + 1 == length(u):
            return reduced_word(v) + (s,)
    raise ArithmeticError(f"No right descent for nonidentity window {u}")


def reachable(start, neighbors):
    seen, todo = {start}, [start]
    while todo:
        for v in neighbors(todo.pop()):
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return seen


def j_coset(u):
    # Right multiplication by J permutes only the first three entries.
    return reachable(u, lambda v: (right(v, s) for s in J))


@cache
def coset_max_length(u):
    return max(map(length, j_coset(u)))


def in_MJ(u):
    # A finite parabolic coset has a unique longest element, its Bruhat maximum.
    return length(u) == coset_max_length(u)


def lower_interval_graph(top):
    nodes = {E}
    for s in reduced_word(top):
        nodes |= {right(u, s) for u in nodes}  # Bruhat subword criterion

    graph = {u: set() for u in nodes}
    for v in nodes:
        word = reduced_word(v)
        for k in range(len(word)):
            # Deleting s from v = p s h gives u = p h = (p s p^-1) v.
            # Strong exchange gives every downward reflection neighbor this way.
            # The deleted expression need not be reduced: these are not just covers.
            u = reduce(right, word[:k] + word[k + 1:], E)
            graph[v].add(u)
            graph[u].add(v)
    return graph


def main():
    named = {"x": x, "z": z, "w": w}
    print("Ambient group: standard window realization of the A_3^(1) Kac-Moody Weyl group")
    print("Window membership in W:", {k: valid_window(u) for k, u in named.items()})
    if not (valid_window(x) and valid_window(w)):
        print("VERDICT: DOES-NOT-REFUTE")
        return

    WJ = j_coset(E)
    finite_J = all(right(u, s) in WJ for u in WJ for s in J)
    print(f"|W_J|={len(WJ)}, finite enumeration closed under J={finite_J}")

    graph = lower_interval_graph(w)
    # Distinct neighboring vertices give distinct left reflections t = v u^-1.
    defect = {u: len(neighbors) - length(w) for u, neighbors in graph.items()}
    print(f"Reduced word for w={reduced_word(w)}, |I_w|={len(graph)}, x<=w={x in graph}")
    for name, u in named.items():
        if valid_window(u):
            print(f"{name}={u}: length={length(u)}, coset max length={coset_max_length(u)}, "
                  f"in M_J={in_MJ(u)}, d_w={len(graph[u]) if u in graph else 'undefined'}, "
                  f"q_w={defect.get(u, 'undefined')}")

    if not (finite_J and in_MJ(x) and in_MJ(w) and x in graph):
        print("VERDICT: DOES-NOT-REFUTE")
        return

    def upward(u):
        return (v for v in graph[u] if length(v) > length(u))

    # Bruhat order is the transitive closure of upward reflection edges.
    interval = reachable(x, upward)
    positive = {u for u in interval if defect[u] > 0}
    print(f"|[x,w]|={len(interval)}, z in [x,w]={z in interval}, "
          f"positive-defect vertices in [x,w]={len(positive)}")
    if positive:
        witness = z if z in positive else min(positive)
        print(f"Positive witness={witness}, d_w={len(graph[witness])}, q_w={defect[witness]}")

    eligible = sorted(v for v in upward(x) if in_MJ(v))
    print(f"Upward reflection neighbors of x in I_w and M_J: {len(eligible)}")
    for v in eligible:
        print(f"  {v}: length={length(v)}, d_w={len(graph[v])}, q_w={defect[v]}")

    conclusion = defect[x] > 0 or any(defect[v] > 0 for v in eligible)
    print(f"Positive defect at x or an eligible neighbor={conclusion}")
    print("VERDICT: REFUTES" if positive and not conclusion else "VERDICT: DOES-NOT-REFUTE")


if __name__ == "__main__":
    main()
```
