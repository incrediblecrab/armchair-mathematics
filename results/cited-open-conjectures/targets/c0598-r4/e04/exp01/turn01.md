```python
from collections import Counter
from functools import reduce
from itertools import combinations
from operator import or_

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def add(A, mask):
    b = 1 << len(A)
    return tuple(n | (b if mask >> i & 1 else 0) for i, n in enumerate(A)) + (mask,)

def has_p6(A):
    def extend(v, allowed, depth):
        nxt = A[v] & allowed
        if depth == 5:
            return bool(nxt)
        remaining = allowed & ~A[v] & ~(1 << v)
        return any(extend(w, remaining, depth + 1) for w in bits(nxt))
    return any(extend(v, ((1 << len(A)) - 1) ^ (1 << v), 1) for v in range(len(A)))

for h in (4, 5, 6):
    full = (1 << h) - 1
    cycle = tuple(1 << ((i - 1) % h) | 1 << ((i + 1) % h) for i in range(h))
    base = add(add(cycle, 0), 1 << h)  # a=h, b=h+1; both miss the hole
    # Anchor bits 1 and 2 denote seeing a and b. A double-seeing
    # connector may be assigned to either side in the later edge completion.
    types = {m: tuple(t for t in (1, 2, 3) if not has_p6(add(base, m | t << h)))
             for m in range(1, full + 1)}
    masks = tuple(m for m, ts in types.items() if ts)
    perms = [tuple(sum(1 << ((s*i + d) % h) for i in bits(m))
                   for m in range(full + 1)) for s in (1, -1) for d in range(h)]
    raw, reps, typed_upper = Counter(), Counter(), Counter()
    covers = []
    def visit(chosen, start, union):
        if union == full:
            q = len(chosen)
            raw[q] += 1
            if all(chosen <= tuple(sorted(p[m] for m in chosen)) for p in perms):
                reps[q] += 1
                covers.append(chosen)
                ways = 1
                for m in chosen:
                    ways *= sum(2 if t == 3 else 1 for t in types[m])
                typed_upper[q] += ways
            return
        for j in range(start, len(masks)):
            m = masks[j]
            if not m & ~union:
                continue
            c = chosen + (m,)
            # Every inclusion-minimal cover and each of its subsets has
            # one private hole bit per selected mask.
            if all(x & ~reduce(or_, (y for y in c if y != x), 0) for x in chosen):
                visit(c, j + 1, union | m)
    visit((), 0, 0)
    assert raw.total() == sum(len({tuple(sorted(p[m] for m in c)) for p in perms})
                              for c in covers)
    print("C", h, "individual masks by allowable anchor types:", dict(Counter(types.values())))
    print(" minimal covers by size, labeled:", dict(sorted(raw.items())),
          "dihedral orbits:", dict(sorted(reps.items())))
    print(" side/anchor assignments before connector-edge tests, on orbit reps:",
          dict(sorted(typed_upper.items())))
    print(" largest-cover representative:", max(covers, key=len), flush=True)
```
