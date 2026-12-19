```python
from itertools import product
from collections import Counter

# p=0, q=1, x=r1=2, y=r2 in {2,3}. P,Q,X,Y are the color
# masks of their open neighborhoods before adding the two outer tips.
# This enumeration also allows X and Y to belong to different fillings.
for y in (2, 3):
    all_rows, triangle_rows = Counter(), Counter()
    worst = None
    for P, Q, X, Y in product(range(16), repeat=4):
        tips = (1 << 2) | (1 << y)
        if P & tips != tips or Q & tips != tips or X & 3 != 3 or Y & 3 != 3:
            continue
        closing = []
        for a, b in product(range(4), repeat=2):
            A, B = 1 << a, 1 << b
            masks = (P | A | B, Q | A | B, X | A, Y | B,
                     3 | (1 << 2), 3 | (1 << y))
            if all(m.bit_count() >= 3 for m in masks):
                closing.append((a, b))
        k = len(closing)
        all_rows[k] += 1
        # Exact failure criterion before using any embedding information.
        assert (not k) == (X == Y == 3 and (not (P & 3) or not (Q & 3)))
        # Every pole-tip rim edge belongs to a triangle of its filling.
        # Its third vertex contributes the same color to both masks.
        if all(U & V for U in (P, Q) for V in (X, Y)):
            triangle_rows[k] += 1
            if worst is None or k < worst[0]:
                worst = (k, (P,Q,X,Y), closing)
    print("y =", y, "all abstract rows:", sum(all_rows.values()),
          "failures:", all_rows[0], "triangle-compatible histogram:",
          sorted(triangle_rows.items()), "minimum example:", worst)

# Independent local check of the unsatisfiable seed core for a larger
# matching seed: use all tip stars and only p's star. Check irredundancy
# by giving a full coloring after deleting any one core test.
for m in (2, 3, 4):
    p, q = 2*m, 2*m+1
    N = [{p,q,i^1} for i in range(2*m)] + [set(range(2*m)), set(range(2*m))]
    core = list(range(2*m)) + [p]
    def failed(c):
        return [v for v in core if len({c[u] for u in N[v]}) < min(3,len(N[v]))]
    # The complete set of pole/tip patterns allowed by all tip stars:
    # each tip star tests its mate's color, independently.
    all_tip_rows = 0
    for cp, cq in product(range(4), repeat=2):
        allowed = [z for z in range(4) if len({cp,cq,z}) == 3]
        for ts in product(allowed, repeat=2*m):
            assert failed((*ts,cp,cq)) == [p]
            all_tip_rows += 1
    base = [2,3]*m + [0,1]
    assert failed(base) == [p]
    for v in range(2*m):
        c = base.copy()
        c[v^1] = 0
        assert failed(c) == [v]
    print("matching pairs:", m, "labeled four-color rows passing all tip stars:",
          all_tip_rows, "passing core: 0; individually indispensable tests:", len(core))
```
