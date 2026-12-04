```python
from itertools import combinations
from math import factorial
from random import Random
from collections import Counter
import numpy as np

M = 630
mask = (1 << M) - 1
slots = list(combinations(range(36), 2))

def rotate(bits, x):
    return ((bits << x) | (bits >> (M - x))) & mask

def table(seed):
    rng = Random(seed)
    fixed = {2:315, 5:126, 7:90, 9:70}
    while True:
        used = {0}
        A = {1:[0]}
        for b in range(2, 35):
            A[b] = [0]
            offset = 0
            for r in range(1, b):
                if b in fixed:
                    p = (r * fixed[b] + offset) % M
                    if p in used:
                        break
                else:
                    p = rng.choice([x for x in range(1, M) if x not in used])
                used.add(p)
                A[b].append((p - offset) % M)
                if r + 1 < b:
                    offset += A[b-r][1]
            else:
                continue
            break
        else:
            assert len(used) == 562
            return A

def color(A, word):
    return sum(A[b][sum(x < b for x in word[i+1:])]
               for i, b in enumerate(word)) % M

def balance(A):
    v = np.zeros(M, dtype=object)
    v[0] = 1
    for b in range(2, 35):
        v = sum((np.roll(v, a) for a in A[b]), np.zeros(M, dtype=object))
    assert min(v) == max(v) == factorial(34) // M
    return v[0]

# Put the unchosen labels before 1 and the chosen labels, increasing,
# between 1 and b. Swapping 1,b changes the color by
# A[b][h+1] + sum(A[j][1] for the h chosen labels).
def first_full(A):
    sums = [1]
    for b in range(2, 35):
        for h, bits in enumerate(sums):
            if bits == mask:
                return b, h
        x = A[b][1]
        sums = [u | rotate(v, x) for u, v in zip(sums+[0], [0]+sums)]
    return None

def exact_witness(A, b, h):
    need = -A[b][h+1] % M
    S = next(s for s in combinations(range(2, b), h)
             if sum(A[j][1] for j in s) % M == need)
    q = [j for j in range(2, b) if j not in S] + [1, *S, b] + list(range(b+1, 35))
    q1 = [b if x == 1 else 1 if x == b else x for x in q]
    c = color(A, q)
    assert c == color(A, q1)
    i, j = slots[c]
    it = iter(q)
    g = [35 if k == i else 36 if k == j else next(it) for k in range(36)]
    def parity(w):
        return sum(x > y for k, x in enumerate(w) for y in w[k+1:]) % 2
    if not parity(g):
        g[i], g[j] = g[j], g[i]
    hits = []
    for u, v in slots:
        e = g.copy()
        e[u], e[v] = e[v], e[u]
        pair = tuple(sorted((e.index(35), e.index(36))))
        if slots[color(A, [x for x in e if x < 35])] == pair:
            assert not parity(e)
            hits.append((u+1, v+1))
    assert (i+1, j+1) in hits
    assert tuple(sorted((g.index(1)+1, g.index(b)+1))) in hits
    print("first table: b,h,chosen,required residue,color =", b,h,S,need,c)
    print("adjacent weights through b-1 =", [A[j][1] for j in range(2,b)])
    print("odd target =", g)
    print("all position swaps giving selected even centers =", hits)

stats = Counter()
for seed in range(32):
    A = table(seed)
    count = balance(A)
    if seed == 0:
        q = list(range(1,35))
        near = {color(A,q)}
        for i,j in combinations(range(34),2):
            q[i],q[j] = q[j],q[i]
            near.add(color(A,q))
            q[i],q[j] = q[j],q[i]
        print("identity distinct, coefficient =", len(near), count)
        assert len(near) == 562
    result = first_full(A)
    stats[result] += 1
    if seed == 0 and result:
        exact_witness(A, *result)
print("first (b,h) with all 630 restricted sums, by number of tables:", sorted(stats.items(), key=str))
```
