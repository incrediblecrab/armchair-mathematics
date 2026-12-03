```python
from itertools import permutations
from collections import Counter

# Two-step product certificate. Write w(x,i) = a_i or b_i according to x_i,
# c_i = a_i*b_i, and let A,B be the parent fiber sensitivities. Choose a
# nonempty D inside the sensitive star at x. Of its branches choose i
# maximizing w(x^i,i). The two-step directed path sum out of x^i is <= A*B.
# Paths via x and then any direction in D contribute
#   w(x^i,i) * sum_{k in D} w(x,k) >= sum_{k in D} c_k.
# Backtracks through the other sensitive directions j at x^i contribute c_j
# each, disjointly from those paths. If D union (star(x^i) minus i) hits every
# minimal accepting block for EVERY candidate i, the sum bounds the packing
# under child capacities <= c_i, independently of which i maximizes the weight.

def classify(n):
    xs = range(1 << n)
    ps = [[sum(((x >> i) & 1) << p[i] for i in range(n)) for x in xs]
          for p in permutations(range(n))]
    seen, counts, residual = set(), Counter(), []
    examples = {}
    for g in range(2, 1 << (1 << n), 2):
        if g in seen:
            continue
        ones = [x for x in xs if g >> x & 1]
        seen.update(sum(1 << p[x] for x in ones) for p in ps)
        mins = [x for x in ones if not any(y != x and y & x == y for y in ones)]
        star = [sum(1 << i for i in range(n)
                    if (g >> x ^ g >> (x ^ (1 << i))) & 1) for x in xs]
        hit = lambda s: all(m & s for m in mins)
        if any(map(hit, star)):
            counts["one step"] += 1
            continue
        proof = None
        for x in xs:
            d = star[x]
            while d:
                covers = [(i, d | (star[x ^ (1 << i)] & ~(1 << i)))
                          for i in range(n) if d >> i & 1]
                if all(hit(s) for i, s in covers):
                    proof = (x, d, covers)
                    break
                d = (d - 1) & star[x]
            if proof is not None:
                break
        if proof is not None:
            counts["two steps"] += 1
            if g in (0x19f8, 0x1bd8):
                examples[hex(g)] = proof
        else:
            residual.append(hex(g))
    print("arity", n, "certificates", dict(counts), "residual", residual,
          "previous exceptions (root, directions, branch covers)", examples)

for n in range(1, 5):
    classify(n)
```
