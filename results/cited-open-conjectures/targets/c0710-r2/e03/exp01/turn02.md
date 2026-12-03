```python
from itertools import combinations
from math import gcd
from collections import Counter
from pysat.solvers import Minicard

def canonical(t):
    t = sorted(t)
    g = gcd(*(x - t[0] for x in t[1:]))
    u = tuple((x - t[0]) // g for x in t)
    return min(u, tuple(u[-1] - x for x in reversed(u)))

def avoiding_support(bound):
    with Minicard() as s:
        s.add_clause([1])  # Translate the first selected index to 0.
        s.add_atmost(list(range(-57, 0)), 44)  # Select at least 13.
        for d in range(1, 19):
            for a in range(57 - 3*d):
                s.add_clause([-(a + j*d + 1) for j in range(4)])
        # Forbid five selected points in any (bound+1)-term arithmetic
        # window. Include truncated windows at the right boundary.
        for d in range(1, 15):
            for a in range(57 - 4*d):
                window = list(range(a + 1, min(58, a + 2 + bound*d), d))
                s.add_atmost(window, 4)
        if not s.solve():
            return None
        return sorted(i - 1 for i in s.get_model() if 1 <= i <= 57)[:13]

for bound in range(17, 3, -1):
    S = avoiding_support(bound)
    print("Avoiding every normalized span <=", bound, "and every four-term AP:",
          S if S is not None else "UNSAT", flush=True)
    if S is not None:
        classes = Counter(canonical(t) for t in combinations(S, 5))
        assert len(S) == 13 and min(p[-1] for p in classes) > bound
        assert all(not all(a+j*d in S for j in range(4))
                   for d in range(1, 19) for a in range(57-3*d))
        print("Remaining classes of span <=18, with multiplicities:",
              sorted((p, n) for p, n in classes.items() if p[-1] <= 18))
        break
```
