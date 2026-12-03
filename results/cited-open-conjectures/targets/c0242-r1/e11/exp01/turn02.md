```python
from math import comb
from fractions import Fraction
from sympy import primerange
import numpy as np

def setup(n):
    parent = list(range(n + 1))
    def root(k):
        while parent[k] != k:
            parent[k] = parent[parent[k]]
            k = parent[k]
        return k
    for order, d in ((8252, 2063), (8254, 4127)):
        for s in range(n - order + 1):
            for i in range(s + d, s + order + 1, d):
                x, y = sorted((root(s), root(i)))
                parent[y] = x
    rep = [root(k) for k in range(n + 1)]
    aliases = [(k, v) for k, v in enumerate(rep) if k != v]
    def interval(i, j):
        assert 0 <= i <= j <= n
        return ((1 << (j - i + 1)) - 1) << i
    def collapse(mask):
        for k, v in aliases:
            if mask & (1 << k):
                mask = (mask ^ (1 << k)) | (1 << v)
        return mask
    def support(p):
        a, r = divmod(n - 3, p)
        assert a in (1, 2) and r + 3 < p
        return collapse(sum(interval(j*p, j*p+r+3) for j in range(a+1)))
    # These are precisely the all-zero restrictions certified in turn 1.
    known = support(8147) | support(4111)
    pool = {int(p): support(int(p)) for p in primerange(3001, n-2)
            if (n-3)//p in (1, 2) and (n-3)%p+3 < p
            and p < 8147 and p != 4111}
    N = n if n % 2 else n - 1
    goal = collapse(interval(3137, N-3137))
    return aliases, known, pool, goal

def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def columns(n, p, aliases):
    a, r = divmod(n - 3, p)
    inv = [0, 1]
    row = [1]
    for i in range(1, r+1):
        if i >= 2:
            inv.append(-(p//i)*inv[p%i] % p)
        row.append(-row[-1]*(r+1-i)*inv[i] % p)
    b = np.array(row, dtype=np.int32)
    C = np.zeros((n+1, 4), dtype=np.int32)
    for j in range(a+1):
        v = (((-1)**j * comb(a, j)) * b) % p
        for s in range(4):
            k = j*p+s
            C[k:k+r+1, s] = v
    for k, v in aliases:
        C[v] += C[k]
        C[k] = 0
    return C % p

def pack(v):
    return sum(int(x) << (16*s) for s, x in enumerate(v))

def join(n, p, aliases, used, supp, states):
    C = columns(n, p, aliases)
    free = list(indices(supp & ~used))
    h = len(free)//2
    P, H = np.uint64(pack([p]*4)), np.uint64(pack([32768]*4))
    def add(x, y):
        t = x + y
        return t - ((((t | H) - P) & H) >> np.uint64(15))*np.uint64(p)
    def table(coords, sign):
        A = np.zeros(1 << len(coords), dtype=np.uint64)
        for i, k in enumerate(coords):
            z = np.uint64(pack((sign*C[k]) % p))
            m = 1 << i
            A[m:2*m] = add(A[:m], z)
        return A
    def expand(v, locs):
        return sum(1 << locs[j] for j in indices(v))
    A = table(free[:h], 1)
    perm = np.argsort(A)
    A = A[perm]
    R = table(free[h:], -1)
    live = []
    cache = {}
    old = supp & used
    for z in states:
        ix = z & old
        if ix not in cache:
            target = (-C[list(indices(ix))].sum(axis=0, dtype=np.int64)) % p if ix else [0]*4
            need = add(R, np.uint64(pack(target)))
            lo = np.searchsorted(A, need)
            bs = np.flatnonzero(A[np.minimum(lo, len(A)-1)] == need)
            exts = []
            for b in bs.tolist():
                right = expand(b, free[h:])
                end = int(np.searchsorted(A, need[b], side="right"))
                for a in perm[lo[b]:end].tolist():
                    exts.append(right | expand(a, free[:h]))
            cache[ix] = exts
        live.extend(z | e for e in cache[ix])
    return live

for n in range(8252, 8256):
    aliases, used, pool, goal = setup(n)
    schedule = []
    virtual = used
    while goal & ~virtual:
        p = min(pool, key=lambda p: ((pool[p] & ~virtual).bit_count(), -p))
        supp = pool.pop(p)
        schedule.append((p, (supp & ~virtual).bit_count(), supp))
        virtual |= supp
    print("schedule", n, "steps", len(schedule), "exposures above 38",
          [(p, f) for p, f, _ in schedule if f > 38], flush=True)
    states = [0]
    for step, (p, f, supp) in enumerate(schedule):
        if f > 38:
            print("frontier", n, p, "free", f, "old states", len(states),
                  "nonzero states", sum(z != 0 for z in states),
                  "next scheduled", [(q, g) for q, g, _ in schedule[step+1:step+5]], flush=True)
            break
        states = join(n, p, aliases, used, supp, states)
        assert 0 in states
        used |= supp
        if step < 8 or len(states) != 1 or f >= 32:
            print("joined", n, p, f, len(states), flush=True)
    else:
        N = n if n % 2 else n-1
        q = Fraction(3136, N-3136+1)
        B = q/(1-q*q) + 2*q*(1+q*q)/((N-6272)*(1-q*q)**2)
        print("at target", n, "states", len(states), "constant blocks",
              sum((z & goal) in (0, goal) for z in states), "B", B, flush=True)
```
