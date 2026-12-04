```python
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter
from pysat.solvers import Minisat22

H = (0b0101, 0b1001, 0b0110, 0b1010)  # 13, 14, 23, 24
wanted = {1 << i: True for i in range(4)}
for i, j in combinations(range(4), 2):
    wanted[(1 << i) | (1 << j)] = (i != 0)
wanted[0b1110] = False

def search(order):
    # 0 denotes uncolored. x is first, the self-looping sink is last.
    labels = (0,) + order + (0,)
    n = len(labels)
    bit = [1 << (c-1) if c else 0 for c in labels]
    cnf = [[1]]
    last = 1

    def fresh():
        nonlocal last
        last += 1
        return last

    @lru_cache(None)
    def or_gate(key):
        p = fresh()
        cnf.append([-p, *key])
        cnf.extend([p, -a] for a in key)
        return p

    def OR(xs):
        a = set(xs)
        if 1 in a or any(-v in a for v in a):
            return 1
        a.discard(-1)
        if not a:
            return -1
        if len(a) == 1:
            return next(iter(a))
        return or_gate(tuple(sorted(a)))

    def AND(xs):
        return -OR(-a for a in xs)

    edge = {(i,j): fresh() for i in range(n-1) for j in range(i+1,n)}
    adam = [fresh() for _ in range(n-1)]
    for i in range(n-1):
        cnf.append([edge[i,j] for j in range(i+1,n)])

    @lru_cache(None)
    def safe(i, T, B):
        T |= bit[i]
        rows = [h for r,h in enumerate(H) if B & (1 << r)]
        if any((T | h) == 15 for h in rows):
            return -1
        if i == n-1:
            return 1
        kids = [(edge[i,j], safe(j,T,B)) for j in range(i+1,n)]
        exists_safe = OR(AND((e,w)) for e,w in kids)
        all_safe = AND(OR((-e,w)) for e,w in kids)
        if exists_safe == all_safe:
            return all_safe
        return OR((AND((adam[i],exists_safe)), AND((-adam[i],all_safe))))

    roots = {B: safe(0,0,B) for B in wanted}
    cnf.extend([p if wanted[B] else -p] for B,p in roots.items())
    with Minisat22(bootstrap_with=cnf) as solver:
        if not solver.solve():
            return None
        model = set(solver.get_model())

    succ = [[j for j in range(i+1,n) if edge[i,j] in model] for i in range(n-1)]
    A = {i for i in range(n-1) if adam[i] in model}
    assert all(succ)

    # Independently enumerate the terminal outcomes of all suffix policies.
    # An outcome is a bitset of prefix rows on which Eve can win against it.
    @lru_cache(None)
    def outcomes(i,T):
        T |= bit[i]
        if i == n-1:
            return {sum(1 << r for r,h in enumerate(H) if (T | h) == 15)}
        children = [outcomes(j,T) for j in succ[i]]
        if i in A:
            return set.union(*children)
        values = {0}
        for choices in children:
            values = {v | w for v in values for w in choices}
        return values

    losses = sorted(outcomes(0,0))
    table = {B: any(not (B & loss) for loss in losses) for B in range(1,16)}
    assert all(table[B] == v for B,v in wanted.items())
    return dict(labels=labels, Adam=sorted(A), successors=succ,
                attainable_loss_bitsets=losses,
                safe_groups=[B for B in table if table[B]])

def main():
    for k in range(3):
        counts = Counter()
        for p in permutations((1,2,3,4)):
            # Exchanging the two prefix choices (1 3)(2 4) fixes the query
            # and pairs each color order with one having 1 and 3 reversed.
            if p.index(1) > p.index(3):
                continue
            for holes in combinations(range(4+k), k):
                it = iter(p)
                order = tuple(0 if i in holes else next(it) for i in range(4+k))
                model = search(order)
                if model is not None:
                    print("SAT", "switches", k, "order", order, model, flush=True)
                    return
                counts["UNSAT"] += 1
        print("switches", k, "order representatives", dict(counts),
              "labeled-color orders covered", 2*counts["UNSAT"], flush=True)
main()
```
