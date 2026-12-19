```python
from itertools import product
from functools import reduce
from operator import xor
from math import comb

q, K = 8, 24
FULL = (1 << (8 * (K + 1))) - 1
ONES = FULL // 255
low = [ONES * ((1 << (8-z)) - 1) for z in range(8)]

# Bit 8*d+z means size d and cyclic sum z. Discard sizes above K.
def add_pair(v, d, z):
    rotated = ((v & low[z]) << z) | ((v & (FULL ^ low[z])) >> (8-z))
    return (rotated << (8*d)) & FULL

def pairs(v):
    while v:
        b = v & -v
        yield divmod(b.bit_length()-1, 8)
        v ^= b

def convolve(a, b):
    if a.bit_count() < b.bit_count():
        a, b = b, a
    out = 0
    for d, z in pairs(b):
        out |= add_pair(a, d, z)
    return out

# A profile containing another profile cannot be the only counterexample:
# every witness from the smaller profile remains available in the larger.
def minimal(reps):
    kept = {}
    for v in sorted(reps, key=int.bit_count):
        if not any((u & v) == u for u in kept):
            kept[v] = reps[v]
    return kept

def packet(m):
    subsets = []
    for mask in range(1 << m):
        I = [i for i in range(m) if mask >> i & 1]
        if reduce(xor, (i+1 for i in I), 0) == 0:
            subsets.append(I)
    reps = {}
    for a in product(range(4), repeat=m):
        v = 0
        for I in subsets:
            v |= 1 << (8*len(I) + sum(a[i] for i in I) % 8)
        reps.setdefault(v, a)
    mins = minimal(reps)
    print("packet", m, "subsets, maps, profiles, minimal:",
          len(subsets), 4**m, len(reps), len(mins), flush=True)
    return mins

def powers(reps):
    levels = [{1: None}]
    cur = {v: 1 for v in reps}
    for _ in range(5):
        cur = {v: convolve(u, v) for v, u in cur.items()}
        levels.append(minimal({u: reps[v] for v, u in cur.items()}))
    return levels

def tails(n):
    for a in range(n+1):
        for b in range(n-a+1):
            for c in range(n-a-b+1):
                yield a,b,c,n-a-b-c

def dual_tail(t):
    v = 1
    for z, count in enumerate(t):
        for _ in range(count):
            v |= add_pair(v, 1, z)
    return sum(1 << (8*(K-d) + (-z)%8) for d,z in pairs(v))

def main():
    F, P = powers(packet(7)), powers(packet(6))
    for h in range(6):
        combined = {}
        for f, fa in F[h].items():
            for p, pa in P[5-h].items():
                combined.setdefault(convolve(f, p), (fa, pa))
        C = minimal(combined)
        T = minimal({dual_tail(t): t for t in tails(16-h)})
        least = K*8+9
        for w, maps in C.items():
            for v, t in T.items():
                n = (w & v).bit_count()
                if n == 0:
                    print("CANDIDATE q,h,full,punctured,tail:", q,h,*maps,t, flush=True)
                    return
                least = min(least, n)
        raw = (4**7 if h else 1)*(4**6 if h<5 else 1)*comb(19-h,3)
        print("h", h, "raw configurations", raw, "minimal packet/tail profiles",
              len(C), len(T), "minimum matching (size,residue) pairs", least, flush=True)
    print("All q=8 configurations admit a 24-term zero sum.")
main()
```
