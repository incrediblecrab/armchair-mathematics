```python
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from functools import cache
from math import comb, prod
from operator import mul

P = 998244353
sizes, children = [], []

def forests(total, hi):
    if total == 0:
        yield ()
        return
    hi = min(hi, bisect_right(sizes, total) - 1)
    for i in range(hi, -1, -1):
        for rest in forests(total - sizes[i], i):
            yield (i,) + rest

for s in range(1, 10):
    for branches in forests(s - 1, len(sizes) - 1):
        sizes.append(s)
        children.append(branches)
assert [sizes.count(s) for s in range(1, 10)] == [1, 1, 2, 4, 9, 20, 48, 115, 286]

def free_trees(n):
    # Unique centroid: every branch has strictly fewer than n/2 vertices.
    yield from forests(n - 1, bisect_right(sizes, (n - 1) // 2) - 1)
    if n % 2 == 0:
        # Two centroids: join the roots of an unordered pair of equal-sized halves.
        lo, hi = bisect_left(sizes, n // 2), bisect_right(sizes, n // 2)
        for i in range(lo, hi):
            for j in range(lo, i + 1):
                yield (j,) + children[i]

def evaluator(q):
    w = tuple(pow(1 - pow(q, j, P), -1, P) for j in range(1, 20))
    factors = []

    @cache
    def product_of_factors(ids):
        if not ids:
            return (1,)
        a, b = factors[ids[0]], product_of_factors(ids[1:])
        c = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] += x * y
        return tuple(x % P for x in c)

    for branches in children:
        b = product_of_factors(branches)  # B_U(z)/z
        s = sum(map(mul, b, w)) % P
        factors.append((s,) + tuple(-x % P for x in b))  # S_U - B_U(z)

    # Incorporate the first branch into the linear functional z^j -> 1/(1-q^j).
    kernels = [
        tuple(sum(map(mul, f, w[k:])) % P for k in range(19 - size))
        for f, size in zip(factors, sizes)
    ]

    def evaluate(branches):
        tail = product_of_factors(branches[1:])
        kernel = kernels[branches[0]]
        assert len(tail) <= len(kernel)
        return sum(map(mul, tail, kernel)) % P
    return evaluate

at3, at243 = evaluator(3), evaluator(243)

def parents(tree):
    p = [-1]
    def visit(branches, u):
        for i in branches:
            v = len(p)
            p.append(u)
            visit(children[i], v)
    visit(tree, 0)
    return p

def numerator(p):
    # Independent edge inclusion-exclusion. Process children before parents.
    n = len(p)
    mass, closed, terms = [1] * n, [], Counter()
    def visit(v, sign):
        if v == 0:
            terms[tuple(sorted(closed + [mass[0]]))] += sign
            return
        s, u = mass[v], p[v]
        closed.append(s)
        visit(v - 1, sign)
        closed.pop()
        mass[u] += s
        visit(v - 1, -sign)
        mass[u] -= s
    visit(n - 1, 1)
    assert sum(abs(c) for c in terms.values()) == 2 ** (n - 1)

    D = [1]
    for j in range(1, n + 1):
        D = [a - b for a, b in zip(D + [0]*j, [0]*j + D)]
    N = [0] * (comb(n, 2) + 1)
    for parts, c in terms.items():
        f = D.copy()
        for s in parts:
            for j in range(s, len(f)):
                f[j] += f[j - s]
            assert not any(f[-s:])
            del f[-s:]
        for j, x in enumerate(f):
            N[j] += c * x
    return tuple(N)

def checked_numerator(tree):
    p = parents(tree)
    N = numerator(p)
    for q, evaluate in ((3, at3), (243, at243)):
        d = prod(1 - pow(q, j, P) for j in range(1, len(p) + 1)) % P
        assert d and sum(x * pow(q, j, P) for j, x in enumerate(N)) % P == d * evaluate(tree) % P
    return N

def canonical_code(p):
    adj = [[] for _ in p]
    for v in range(1, len(p)):
        adj[v].append(p[v])
        adj[p[v]].append(v)
    def rooted(v, u):
        return "(" + "".join(sorted(rooted(w, v) for w in adj[v] if w != u)) + ")"
    return min(rooted(v, -1) for v in range(len(p)))

for n, expected in ((18, 123867), (19, 317955)):
    checked_numerator(next(free_trees(n)))
    first, ties = {}, {}
    total = 0
    for tree in free_trees(n):
        total += 1
        a = at3(tree)
        if a in first:
            ties.setdefault(a, [first[a]]).append(tree)
        else:
            first[a] = tree
    assert total == expected
    distinct_joint = len(first) - len(ties)
    surviving_pairs = equal_pairs = 0
    for idx, (a, group) in enumerate(ties.items()):
        refined = defaultdict(list)
        for tree in group:
            refined[at243(tree)].append(tree)
        distinct_joint += len(refined)
        if idx == 0:
            print("Example first-stage tie:", n, "q=3 residue:", a,
                  "(parent vector, q=243 residue):", [(parents(t), at243(t)) for t in group])
        for b, candidates in refined.items():
            if len(candidates) < 2:
                continue
            surviving_pairs += comb(len(candidates), 2)
            exact = defaultdict(list)
            for t in candidates:
                exact[checked_numerator(t)].append(parents(t))
            for N, ps in exact.items():
                if len(ps) >= 2:
                    codes = [canonical_code(p) for p in ps]
                    assert len(set(codes)) == len(ps)
                    equal_pairs += comb(len(ps), 2)
                    print("COUNTEREXAMPLE:", n, "parents:", ps, "canonical codes:", codes,
                          "common numerator, ascending coefficients:", N, flush=True)
    print(dict(order=n, trees=total, distinct_at_3=len(first),
               tied_pairs_at_3=sum(comb(len(g), 2) for g in ties.values()),
               distinct_joint_residues=distinct_joint, pairs_needing_numerator=surviving_pairs,
               exact_collision_pairs=equal_pairs), flush=True)
```
