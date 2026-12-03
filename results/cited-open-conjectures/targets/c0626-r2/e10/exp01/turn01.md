```python
from itertools import product, combinations_with_replacement
from math import comb

P = list(product(range(5), repeat=3))
targets = [t for t in combinations_with_replacement(range(5), 4)
           if sum(t) % 5 == 4]
FULL = (1 << 125) - 1
layers = sum(1 << (125*j) for j in range(11))

# In layer j, bit u queries j hypothetical future extras of spatial sum u.
# These hypothetical extras need not be realizable: only the eventual
# query (j,u)=(0,0) decides whether a real prefix misses the target.
rotations = []
for x in P:
    ops = []
    for axis, step in enumerate((25, 5, 1)):
        r = x[axis]
        if r:
            keep = sum(1 << i for i, u in enumerate(P) if u[axis] < 5-r)
            ops.append((r*step, keep*layers, (5-r)*step, (FULL^keep)*layers))
    rotations.append(ops)

def initial(t):
    h = 0
    for j in range(11):
        for i, (a,b,c) in enumerate(P):
            u = (j-a-b-c, a, b, c)
            if j + sum((q-r) % 5 for q,r in zip(t,u)) != 14:
                h |= 1 << (125*j+i)
    return h

def append(h, i):
    # A query still misses iff it misses both without and with the new term.
    shifted = h >> 125
    for right, keep, left, wrap in rotations[i]:
        shifted = ((shifted >> right) & keep) | ((shifted << left) & wrap)
    return h & shifted

def indexed_counts(extra):
    import numpy as np
    d = np.zeros((15,5,5,5), dtype=np.int64)
    d[0,0,0,0] = 1
    vertices = [(0,0,0), (1,0,0), (0,1,0), (0,0,1)]
    for x in vertices*4 + list(extra):
        d[1:] += np.roll(d[:-1], x, axis=(1,2,3))
    assert int(d[14].sum()) == comb(16+len(extra),14)
    return d[14]

def search(t):
    counts = [0]*11
    path = []
    def visit(h, lo):
        d = len(path)
        counts[d] += 1
        assert h & 1
        if d == 10:
            return tuple(P[i] for i in path)
        candidates = ((h >> 125) & FULL) & -(1 << lo)
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            i = bit.bit_length()-1
            path.append(i)
            answer = visit(append(h,i), i)  # i can be picked again
            path.pop()
            if answer is not None:
                return answer
        return None
    answer = visit(initial(t), 0)
    return counts, answer

print("Target orbits:", targets, flush=True)
for t in targets:
    if sum(t) == 14:
        continue
    counts, witness = search(t)
    print("t =", t, "surviving sorted prefixes by depth =", counts, flush=True)
    if witness is not None:
        layer = indexed_counts(witness)
        print("Ten extras:", witness, "target b:", t[1:],
              "indexed N14(b):", int(layer[t[1:]]),
              "attained targets:", int((layer > 0).sum()), flush=True)
        assert layer[t[1:]] == 0
        break
else:
    print("All ten-extra multisets attain all 125 targets.")
    short = indexed_counts([(0,0,0)]*9)
    print("Sharpness: nine zero extras, indexed N14(0) =", int(short[0,0,0]))
```
