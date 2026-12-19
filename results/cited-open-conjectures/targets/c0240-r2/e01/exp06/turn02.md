```python
from collections import Counter
from functools import lru_cache
from random import Random
from time import monotonic

@lru_cache(maxsize=16384)
def extend(span, c):
    result = span
    while span:
        bit = span & -span
        result |= 1 << ((bit.bit_length() - 1) ^ c)
        span -= bit
    return result

def test(q, B):
    v, k = q*q + q + 1, q + 1
    assert sorted((x-y) % v for x in B for y in B if x != y) == list(range(1, v))
    lines = [tuple((x+i) % v for x in B) for i in range(v)]
    incident = [[i for i, L in enumerate(lines) if x in L] for x in range(v)]
    rng = Random(q)
    deadline = monotonic() + 85
    nodes = 0

    class Restart(Exception):
        pass

    while monotonic() < deadline:
        start = nodes
        a, spans = [0]*v, [1]*v  # Bit z in spans[i] represents vector z.
        order = list(range(v))
        rng.shuffle(order)

        def put(x, c):
            a[x] = c
            for i in incident[x]:
                spans[i] = extend(spans[i], c)

        for j, x in enumerate(B):
            put(x, 1 << j)

        def search():
            nonlocal nodes
            nodes += 1
            if nodes - start > 4000 or monotonic() >= deadline:
                raise Restart
            best_x, best_count = None, 1 << k
            for x in order:
                if a[x]:
                    continue
                forbidden = 0
                for i in incident[x]:
                    forbidden |= spans[i]
                domain = ((1 << (1 << k)) - 1) ^ forbidden
                count = domain.bit_count()
                if not count:
                    return False
                if count < best_count:
                    best_x, best_count, choices = x, count, domain
            if best_x is None:
                return True
            x = best_x
            old = [spans[i] for i in incident[x]]
            candidates = [c for c in range(1, 1 << k) if choices >> c & 1]
            rng.shuffle(candidates)
            for c in candidates:
                put(x, c)
                if search():
                    return True
                a[x] = 0
                for i, s in zip(incident[x], old):
                    spans[i] = s
            return False

        try:
            solved = search()
        except Restart:
            continue
        if not solved:
            print("q =", q, "no basis labeling exists", flush=True)
            return

        # Independent check: every nonzero XOR difference must hit every line.
        masks = [sum(1 << x for x in L) for L in lines]
        D = [sum(((t & c).bit_count() % 2) << x for x, c in enumerate(a))
             for t in range(1 << k)]
        hits = Counter(sum(bool(d & L) for L in masks) for d in D[1:])
        assert len(set(D)) == 1 << k and hits == {v: (1 << k) - 1}
        upper = (1 << v) // len(D)
        star = 1 << (v - masks[0].bit_count())
        assert upper == star
        print("q =", q, "B =", B, "columns =", a, flush=True)
        print("lines hit : nonzero differences =", dict(hits),
              "coset upper bound = star =", star, flush=True)
        return
    print("q =", q, "basis search inconclusive after", nodes, "nodes", flush=True)

test(4, (0, 1, 4, 14, 16))
test(5, (0, 1, 3, 8, 12, 18))
```
