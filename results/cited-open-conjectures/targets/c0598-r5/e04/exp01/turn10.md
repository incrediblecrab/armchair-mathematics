```python
from itertools import permutations, combinations
from collections import Counter
import numpy as np

# Test the 16-vertex P6-free, three-cop K from the joint-star experiment
# without prescribing how ANY neighbor of 0 attaches to K.
n = 16
F = (1 << n)-1
steps = (1, 2, 4, 8, 15)
A = [sum(1 << (x ^ s) for s in steps) for x in range(n)]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def pcount(H, k, early=False):
    def dfs(v, left, h):
        if h == k:
            return 1
        total = 0
        for y in bits(H[v] & left):
            total += dfs(y, left & ~H[v], h+1)
            if early and total:
                return 1
        return total
    total = 0
    for v in range(len(H)):
        total += dfs(v, ((1 << len(H))-1) ^ (1 << v), 1)
        if early and total:
            return 1
    return total//2

def add(H, mask):
    return [s | ((1 << len(H)) if mask >> i & 1 else 0)
            for i,s in enumerate(H)] + [mask]

def game2(H, region):
    N = np.array([s | (1 << i) for i,s in enumerate(H)], dtype=np.uint32)
    nb = [list(bits(int(s))) for s in N]
    D = np.uint32(region) & ~(N[:,None] | N[None,:])
    while True:
        E = np.zeros_like(D)
        for i in bits(region):
            E |= ((D >> i) & 1)*N[i]
        L = np.stack([np.bitwise_and.reduce(E[B], axis=0) for B in nb])
        E = D & np.stack([np.bitwise_and.reduce(L[:,B], axis=1) for B in nb], axis=1)
        if np.array_equal(D,E):
            return int(np.count_nonzero(D)), len(H)**2
        D = E

autos = []
for f in permutations(steps):
    lin = [0]*16
    for x in range(1,16):
        lo = x & -x
        lin[x] = lin[x ^ lo] ^ f[lo.bit_length()-1]
    assert lin[15] == f[4]
    for v in range(16):
        autos.append(tuple(v ^ y for y in lin))
assert len(set(autos)) == 1920
def image(m,f):
    return sum(1 << f[i] for i in bits(m))
def orbit(m,group):
    return {image(m,f) for f in group}

print("K P4/P5/P6, two-cop nonempty/total ordered openings:",
      [pcount(A,k) for k in (4,5,6)],game2(A,F),flush=True)
seen = set()
types = Counter()
hard = {}
for m in range(1,F+1):
    if m in seen:
        continue
    orb = orbit(m,autos)
    seen.update(orb)
    H = add(A,m)
    if pcount(add(H,1 << n),6,True):
        kind = "P6"
    else:
        z,total = game2(H,F)
        assert z in (0,total)
        kind = "hard" if z else "two mobile clear"
        if z:
            hard[m] = orb
    types[kind,"orbits"] += 1
    types[kind,"masks"] += len(orb)
assert len(seen)==F
print("all boundary masks with 0-w and 0 anticomplete to K:",sorted(types.items()),flush=True)
allhard = set().union(*hard.values()) if hard else set()
print("hard mask orbits (representative,size,weight):",
      [(m,m.bit_count(),len(o)) for m,o in hard.items()],flush=True)

# If w is parked, a nonadjacent w' can be the first exit from K only
# when its mask contains a vertex missed by w. For an inclusion-maximal
# mask w we need only test incomparable masks w'. Exact induced P6 test
# on K+w+w'+0 (no edge ww'); quotient w' by the stabilizer of w.
for m,orb in hard.items():
    group = [f for f in autos if image(m,f)==m]
    assert len(orb)*len(group)==1920
    rest = {s for s in allhard if (m & ~s) and (s & ~m)}
    first = len(rest)
    hist = Counter()
    viable = []
    while rest:
        s = min(rest)
        O = orbit(s,group)
        rest -= O
        H = add(add(add(A,m),s),(1 << n) | (1 << (n+1)))
        bad = pcount(H,6,True)
        hist["P6" if bad else "possible nonadjacent exit"] += len(O)
        if not bad:
            viable.append((s,len(O)))
    assert sum(hist.values())==first
    print("w mask",m,"incomparable hard w':",dict(hist),"surviving orbit reps:",
          viable[:25],flush=True)
```
