```python
from itertools import product
from random import Random
from collections import Counter

# H is the deletion. The fixed Hamilton cycle carries one unit on each arc,
# so both margins are exactly 1 on H and 0 at the reinserted vertex d.
rng = Random(50137)
examples = {}
full_counts = {}
seen_random = Counter()

def examine(F, exhaustive):
    n = len(F)
    U = (1 << n) - 1
    C = list(F)
    for i, row in enumerate(F):
        for j in range(n):
            if row >> j & 1:
                C[i] |= F[j]
    col = [sum(((F[i] >> j) & 1) - (((C[i] ^ F[i]) >> j) & 1)
               for i in range(n)) for j in range(n)]
    if max(col) > 0:
        return
    base = sum(col)
    if base + n - 1 <= 0:
        return
    if exhaustive:
        full_counts[n]["deletions_passing_filters"] += 1
    for I in range(1, U):
        incoming = [i for i in range(n) if I >> i & 1]
        outside = [i for i in range(n) if not (I >> i & 1)]
        credit = base + len(incoming) - sum(bool(F[i] & I) for i in outside)
        if credit <= 0:
            continue
        internal = [(i, (i+1) % n) for i in incoming if I >> ((i+1) % n) & 1]
        assert internal
        O = U ^ I
        while O:
            K = {i: O & ~C[i] for i in incoming}
            surplus = credit - sum(k.bit_count() for k in K.values())
            if surplus > 0:
                rows = []
                for i, k in internal:
                    if K[i]:
                        continue
                    joint = tuple(q for q in outside if F[q] & I == (1 << i | 1 << k))
                    drop = F[i] & I == 1 << k
                    rows.append((i, k, K[k], joint, drop))
                assert rows
                forced = (all(a[2] for a in rows), all(a[3] for a in rows),
                          all(a[4] for a in rows))
                if exhaustive:
                    full_counts[n][forced] += 1
                else:
                    seen_random[forced] += 1
                examples.setdefault(forced, (n, F, I, O, col, surplus, rows))
            O = (O-1) & (U ^ I)

def template(n):
    F = [1 << ((i+1) % n) for i in range(n)]
    pairs = [(i,j) for i in range(n) for j in range(i+1,n)
             if not (F[i] >> j & 1 or F[j] >> i & 1)]
    return F, pairs

for n in range(3, 7):
    full_counts[n] = Counter()
    start, pairs = template(n)
    for choices in product(range(3), repeat=len(pairs)):
        F = start[:]
        for (i,j), t in zip(pairs, choices):
            if t == 1:
                F[i] |= 1 << j
            elif t == 2:
                F[j] |= 1 << i
        examine(tuple(F), True)
    print("exhaustive", n, dict(full_counts[n]), flush=True)

if (True,True,True) not in examples:
    for trial in range(18000):
        n = rng.randrange(7, 11)
        F, pairs = template(n)
        p = rng.random()
        for i,j in pairs:
            if rng.random() < p:
                if rng.randrange(2):
                    i,j = j,i
                F[i] |= 1 << j
        examine(tuple(F), False)
        if (True,True,True) in examples:
            break

print("forced bits = dirty partner, joint exterior loss, clean coefficient drops")
for key, (n,F,I,O,col,surplus,rows) in sorted(examples.items()):
    print(key, "n", n, "H outmasks", F, "I,O", I,O, "deletion column sums", col,
          "uniform surplus", surplus, "all eligible (i,k,K_k mask,joint,drop)", rows)
```
