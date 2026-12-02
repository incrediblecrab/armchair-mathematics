```python
from itertools import combinations, product
from collections import Counter
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Check deletion closure of the same search: keep the upper bound 13,
# drop the lower bound 8, and ask whether all *colored* elements can be
# unsafe, without requiring the singleton p to be unsafe.
def check(n):
    points = tuple(product(range(n), repeat=2))
    lines = set()
    for (x, y), (u, v) in combinations(points, 2):
        if x != u:
            lines.add(tuple(q for q in points
                            if (u-x)*(q[1]-y) == (v-y)*(q[0]-x)))
    counts = Counter()
    for word in product((0, 1), repeat=n):
        if min(word.count(0), word.count(1)) < 2:
            continue
        swap = tuple(1-c for c in word)
        if word != min(word, word[::-1], swap, swap[::-1]):
            continue
        # Columns have prescribed colors but may be empty. Every configuration
        # with >=2 occupied columns of each color extends to such a word.
        pool = IDPool()
        var = {q: pool.id() for q in points}
        cnf = CardEnc.atmost(list(var.values()), bound=13, vpool=pool,
                             encoding=EncType.seqcounter).clauses
        for c in (0, 1):
            cnf.append([var[q] for q in points if word[q[0]] == c])

        def thresholds(xs):
            one, two = pool.id(), pool.id()
            cnf.append([-one] + xs)
            cnf.extend([[-x, one] for x in xs])
            cnf.extend([[-x, -y, two] for x, y in combinations(xs, 2)])
            if len(xs) < 2:
                cnf.append([-two])
            else:
                for i in range(len(xs)):
                    cnf.append([-two] + xs[:i] + xs[i+1:])
            return one, two

        witnesses = {q: [] for q in points}
        for L in sorted(lines):
            (r1, r2), (b1, b2) = [
                thresholds([var[q] for q in L if word[q[0]] == c])
                for c in (0, 1)]
            cnf.extend(([-r2, b1], [-b2, r1], [-r2, -b2]))
            for q in L:
                witnesses[q].append((b2, r2)[word[q[0]]])
        force = pool.id()
        cnf.extend([[-force, -var[q]] + witnesses[q] for q in points])

        with Solver(name='m22', bootstrap_with=cnf) as s:
            # Positive control: fill one whole column of each color.
            cols = {word.index(0), word.index(1)}
            control = [var[q] if q[0] in cols else -var[q] for q in points]
            assert s.solve(assumptions=[-force] + control)
            counts['positive_controls'] += 1
            if s.solve(assumptions=[force]):
                pos = set(s.get_model())
                R, B = [tuple(q for q in points if word[q[0]] == c and var[q] in pos)
                        for c in (0, 1)]
                print('ALL COLORED UNSAFE', n, R, B, flush=True)
                counts['SAT'] += 1
            else:
                counts['UNSAT'] += 1
    print('grid', n, 'nonvertical grid lines', len(lines), dict(counts), flush=True)

for n in (5, 6):
    check(n)
```
