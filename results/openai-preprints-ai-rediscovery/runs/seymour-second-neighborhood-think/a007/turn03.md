```python
import math
import random
import time
from fractions import Fraction
from itertools import product

import numpy as np
from scipy.optimize import linprog

# A column S consists of clones with precisely S as their parents. Its head
# must be a common successor of S. Its cost is paid once by every row in
# S or pointing into S, independently of how many paths that row has.
start = time.monotonic()
rng = random.Random(42431)

def ints(v):
    q = [Fraction(float(t)).limit_denominator(10**7) for t in v]
    d = math.lcm(*(t.denominator for t in q))
    z = [int(d*t) for t in q]
    g = math.gcd(*z)
    return [t // g for t in z] if g else z

def check(pred):
    n = len(pred)
    heads = {}
    for j, p in enumerate(pred):
        s = p
        while s:
            heads[s] = j
            s = (s-1) & p
    if not heads:
        return 1
    sets = list(heads)
    closed = {0: 0}
    def cover(s):
        if s not in closed:
            b = s & -s
            closed[s] = b | pred[b.bit_length()-1] | cover(s ^ b)
        return closed[s]

    # Integer D[s,i] = contribution of one copy of column s to row i.
    s = np.array(sets, dtype=np.int64)[:, None]
    c = np.array([cover(t) for t in sets], dtype=np.int64)[:, None]
    i = np.arange(n)
    D = 2*((s >> i) & 1) - ((c >> i) & 1)
    if np.max(D.sum(axis=1)) <= 0:
        return 1
    res = linprog(np.zeros(n), A_ub=D, b_ub=np.zeros(len(sets)),
                  A_eq=np.ones((1,n)), b_eq=[1], bounds=(0,None), method="highs")
    if res.success:
        y = ints(res.x)
        assert min(y) >= 0 and max(y) > 0
        yy = np.array(y, dtype=object if n*max(y) >= 2**62 else np.int64)
        assert max(D @ yy) <= 0
        return max(y)

    assert res.status == 2, res.message
    prim = linprog(np.ones(len(sets)), A_ub=-D.T, b_ub=-np.ones(n),
                   bounds=(0,None), method="highs")
    assert prim.success, prim.message
    w = ints(prim.x)
    assert min(w) >= 0 and min(D.T @ np.array(w, dtype=object)) > 0
    A = [[0]*n for _ in range(n)]
    for s, weight in zip(sets, w):
        if weight:
            for i in range(n):
                if s >> i & 1:
                    A[i][heads[s]] += weight
    T = [[max([A[i][j]] + [A[k][j] for k in range(n) if A[i][k]])
          for j in range(n)] for i in range(n)]
    assert all(not A[i][j] or not A[j][i] for i,j in product(range(n),repeat=2))
    gaps = [2*sum(a)-sum(t) for a,t in zip(A,T)]
    assert min(gaps) > 0
    print("STRICT INTEGER WITNESS", n, "A =", A, "T =", T, "gaps =", gaps, flush=True)
    raise SystemExit

def extensions(name, base, perms):
    n = len(base)
    full = (1 << n)-1
    maps = []
    for perm in perms:
        assert sorted(perm) == list(range(n))
        table = [0]*(1 << n)
        for t in range(1,1 << n):
            b = t & -t
            table[t] = table[t ^ b] | (1 << perm[b.bit_length()-1])
        assert all(table[base[i]] == base[perm[i]] for i in range(n))
        maps.append(table)
    seen = set()
    tested = largest = 0
    for incoming in range(1 << n):
        avail = full ^ incoming
        outgoing = avail
        while True:
            key = (incoming << n) | outgoing
            if key not in seen:
                if time.monotonic()-start > 225:
                    print(name, "PARTIAL", tested, len(seen), flush=True)
                    return
                p = [base[j] | (((outgoing >> j) & 1) << n) for j in range(n)] + [incoming]
                largest = max(largest, check(p))
                tested += 1
                seen.update((m[incoming] << n) | m[outgoing] for m in maps)
            if not outgoing:
                break
            outgoing = (outgoing-1) & avail
    assert len(seen) == 3**n
    print(name, "all labeled extensions:", len(seen), "checked orbits:", tested,
          "largest exact dual coefficient used:", largest, flush=True)

rows = [[1],[2,6],[0],[2,4],[2,5],[0,1,3],[3]]
base7 = [sum(1 << i for i in range(7) if j in rows[i]) for j in range(7)]
extensions("seven-vertex marked-pair base", base7, [list(range(7))])

qr = {1,3,4,5,9}
def paley(n):
    return [sum(1 << i for i in range(n) if (j-i) % 11 in qr) for j in range(n)]
extensions("Paley 11", paley(11),
           [[(a*i+b) % 11 for i in range(11)] for a in qr for b in range(11)])
extensions("Paley 11 minus vertex 10", paley(10),
           [[(10+a*(i-10)) % 11 for i in range(10)] for a in qr])

count = largest = 0
while count < 6000 and time.monotonic()-start < 240:
    n = rng.randrange(9,19)
    p = [0]*n
    density = rng.uniform(.26,.94)
    # Mutate a cyclic support, keeping its Hamiltonian cycle, so no sink
    # or proper sink component can settle the instance immediately.
    jump = [rng.randrange(2) for _ in range(n)]
    noise = rng.uniform(.03,.6)
    for i in range(n):
        p[(i+1) % n] |= 1 << i
        for j in range(i+2,n):
            if (i == 0 and j == n-1) or rng.random() > density:
                continue
            d = j-i
            forward = (jump[min(d,n-d)] == (d <= n-d))
            if rng.random() < noise:
                forward = not forward
            a,b = (i,j) if forward else (j,i)
            p[b] |= 1 << a
    largest = max(largest, check(p))
    count += 1
print("mutated Hamiltonian supports:", count, "largest exact dual coefficient used:", largest)
```
