```python
from collections import Counter, deque
from itertools import combinations, product


class AuditError(Exception):
    pass


def check(condition, reason):
    if not condition:
        raise AuditError(reason)


def mul(p, q):
    """Permutation product: apply q first."""
    return tuple(p[j] for j in q)


def shortest_words(identity, generators):
    words = {identity: ""}
    queue = deque([identity])
    while queue:
        g = queue.popleft()
        for name, s in generators.items():
            gs = mul(g, s)
            if gs not in words:
                words[gs] = words[g] + name
                queue.append(gs)
    return words


def audit():
    # Double all conventional F4 roots to use integer coordinates. Scaling
    # a normal does not change its reflection. The signed roots span R^4,
    # so their permutations distinguish the actual linear transformations.
    E = [tuple(2 * (i == j) for i in range(4)) for j in range(4)]
    lines = E + [
        tuple(a + sign * b for a, b in zip(E[i], E[j]))
        for i, j in combinations(range(4), 2) for sign in (-1, 1)
    ] + [(1,) + tail for tail in product((-1, 1), repeat=3)]

    def neg(v):
        return tuple(-a for a in v)

    roots = lines + [neg(n) for n in lines]
    root_id = {v: i for i, v in enumerate(roots)}
    check(len(root_id) == len(roots), "duplicate signed roots")

    def perm(f):
        images = [f(v) for v in roots]
        check(set(images) == root_id.keys(), "map does not permute the signed roots")
        return tuple(root_id[v] for v in images)

    def pairing(n, v):
        num = 2 * sum(a * b for a, b in zip(n, v))
        q, r = divmod(num, sum(a * a for a in n))
        check(r == 0, "nonintegral crystallographic pairing")
        return q

    def reflect(n, v):
        k = pairing(n, v)
        return tuple(b - k * a for a, b in zip(n, v))

    simple = [(0, 2, -2, 0), (0, 0, 2, -2), E[3], (1, -1, -1, -1)]
    cartan = tuple(tuple(pairing(n, v) for v in simple) for n in simple)
    print("Cartan matrix in A,B,C,D order:", cartan)
    # This nonsingular finite-type Cartan matrix identifies the Euclidean
    # reflection representation with the simple-root representation of F4.
    check(cartan == ((2, -1, 0, 0), (-1, 2, -1, 0),
                     (0, -2, 2, -1), (0, 0, -1, 2)),
          "could not certify the finite-type F4 Weyl system")

    reflection = {n: perm(lambda v, n=n: reflect(n, v)) for n in lines}
    S = {name: reflection[n] for name, n in zip("ABCD", simple)}
    identity = tuple(range(len(roots)))
    words = shortest_words(identity, S)
    W = tuple(words)
    index = {g: i for i, g in enumerate(W)}
    word = tuple(words[g] for g in W)
    length = tuple(map(len, word))
    H = shortest_words(identity, {k: S[k] for k in "BC"})
    check(H.keys() <= words.keys(), "parabolic enumeration left W")
    print("Weyl type F4; |W| =", len(W), "; J = {B,C}; |W_J| =", len(H))

    # g s_n g^{-1} = s_{g(n)}. Verify that the listed reflections are
    # distinct and exhaust the conjugates of the simple reflections.
    def line(v):
        return v if v in reflection else neg(v)

    conjugate_lines = {line(roots[g[root_id[n]]]) for g in W for n in simple}
    check(conjugate_lines == set(lines) and len(set(reflection.values())) == len(lines),
          "listed reflections do not enumerate T exactly once")
    print("Signed roots:", len(roots), "; verified |T| =", len(lines))

    points = {
        "x": perm(lambda v: (-v[2], -v[3], v[0], v[1])),
        "z": perm(lambda v: (-v[2], -v[1], v[0], -v[3])),
        "w": mul(perm(neg), mul(S["A"], S["D"])),
    }
    print("Membership in W:", {k: g in index for k, g in points.items()})
    x, z, w = (index.get(points[k]) for k in ("x", "z", "w"))
    if x is None or w is None:
        return "DOES-NOT-REFUTE"

    adj = [tuple(index[mul(reflection[n], g)] for n in lines) for g in W]

    def reachable(start, direction):
        # Strong Bruhat order is the transitive closure of the
        # length-increasing reflection edges, not just simple-generator steps.
        seen, stack = {start}, [start]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in seen and direction * (length[v] - length[u]) > 0:
                    seen.add(v)
                    stack.append(v)
        return seen

    lower = reachable(w, -1)
    above = reachable(x, 1)
    interval = lower & above
    degree = {u: sum(v in lower for v in adj[u]) for u in lower}
    defect = {u: d - length[w] for u, d in degree.items()}
    positive = {u for u in interval if defect[u] > 0}

    def describe(u):
        return (word[u] or "e", length[u], degree.get(u), defect.get(u))

    print("x <= w:", x in lower, "; x <= z:", z in above, "; z <= w:", z in lower)
    print("|I_w| =", len(lower), "; |[x,w]| =", len(interval))
    print("Point data (reduced word, length, d_w, q_w):",
          {k: describe(index[g]) for k, g in points.items() if g in index})
    print("Defect counts on unrestricted [x,w]:",
          dict(sorted(Counter(defect[u] for u in interval).items())))
    if positive:
        print("Positive witness:", describe(z if z in positive else min(positive)))

    up = [(n, v) for n, v in zip(lines, adj[x])
          if v in lower and length[v] > length[x]]
    print("Number of upward reflection neighbors of x in I_w:", len(up))

    def audit_cosets(label, coset_product):
        top = {}
        for i, g in enumerate(W):
            if i in top:
                continue
            coset = {index[coset_product(g, h)] for h in H}
            # A unique sink in this finite increasing graph is reached
            # from every coset member, certifying a Bruhat maximum.
            sinks = [u for u in coset if not any(
                v in coset and length[v] > length[u] for v in adj[u])]
            check(len(sinks) == 1, "could not certify a unique coset maximum")
            top.update(dict.fromkeys(coset, sinks[0]))

        print(label, "; number of maximal representatives:", len(set(top.values())))
        for k, g in points.items():
            if g in index:
                i = index[g]
                print(k, "is maximal:", top[i] == i,
                      "; coset maximum (word, length):", describe(top[i])[:2])
        eligible = [(n, v) for n, v in up if top[v] == v]
        print("Upward neighbors in I_w that are maximal (normal, point data):",
              [(n, describe(v)) for n, v in eligible])
        violation = (x in lower and top[x] == x and top[w] == w
                     and bool(positive) and defect[x] <= 0
                     and not any(defect[v] > 0 for _, v in eligible))
        print("All hypotheses and a failed implication on this side:", violation)
        return violation

    # Distinguish the two sides explicitly: a right coset of a subgroup H
    # is its right translate H*g. The orbit g*H under right multiplication
    # is reported for comparison, but does not decide the quoted statement.
    audit_cosets("Comparison only: g W_J", mul)
    refutes = audit_cosets("Quoted right cosets: W_J g", lambda g, h: mul(h, g))
    return "REFUTES" if refutes else "DOES-NOT-REFUTE"


if __name__ == "__main__":
    try:
        verdict = audit()
    except AuditError as exc:
        print("Reason:", exc)
        verdict = "UNDECIDED"
    print("VERDICT:", verdict)
```
