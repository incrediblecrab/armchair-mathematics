```python
from math import comb
from time import monotonic
from fractions import Fraction
from itertools import product, groupby
from sympy import primerange
import numpy as np

def block(k, length):
    return ((1 << length) - 1) << k

def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def intervals(mask):
    return [(g[0], g[-1]) for _, it in groupby(enumerate(positions(mask)), lambda t: t[1]-t[0])
            for g in [[v for _, v in it]]]

patterns = [b for b in product((0, 1), repeat=9)
            if sum((-1)**j * comb(8,j) * b[j] for j in range(9)) == 0]

def chunks(cols, p, bits=15):
    lo = min(len(cols), bits)
    def table(cs):
        t = np.zeros((1 << len(cs), 4), dtype=np.int64)
        for j, v in enumerate(cs):
            h = 1 << j
            t[h:2*h] = (t[:h] + v) % p
        return t
    small = table(cols[:lo])
    for h, off in enumerate(table(cols[lo:])):
        yield h << lo, (small + off) % p

def join(n, p, K, states, support, ties):
    m = n-3
    a, r = divmod(m, p)
    c = [1]
    for i in range(1, r+1):
        c.append(-c[-1]*(r-i+1)*pow(i, -1, p) % p)
    def col(k):
        j, i = divmod(k, p)
        v = (-1)**j * comb(a,j)
        return [v*c[i-s] % p if 0 <= i-s <= r else 0 for s in range(4)]
    free = list(positions(support & ~K))
    mid = len(free)//2
    radix = np.array([1,p,p*p,p**3], dtype=np.int64)
    assert p**4 < 2**63
    lc, rc = [col(k) for k in free[:mid]], [col(k) for k in free[mid:]]
    keys = np.empty(1 << mid, dtype=np.int64)
    for start, v in chunks(lc, p):
        keys[start:start+len(v)] = v @ radix
    perm = np.argsort(keys)
    keys = keys[perm]
    offsets = {}
    for B in states:
        off = tuple(sum(v) % p for v in zip(*map(col, positions(B & support)))) if B & support else (0,)*4
        offsets.setdefault(off, []).append(B)
    newK = K | support
    out = []
    for start, v in chunks(rc, p):
        for off, parents in offsets.items():
            want = ((-v-off) % p) @ radix
            sort = np.argsort(want) if len(keys) >= 65536 else None
            w = want if sort is None else want[sort]
            lo = np.searchsorted(keys, w)
            for h in np.flatnonzero(keys[np.minimum(lo, len(keys)-1)] == w):
                right = start + (int(h) if sort is None else int(sort[h]))
                j = int(lo[h])
                while j < len(keys) and keys[j] == w[h]:
                    mask = int(perm[j]) | (right << mid)
                    add = sum(1 << free[i] for i in positions(mask))
                    for B in parents:
                        G = B | add
                        if all(any(((G ^ opt) & known) == 0 for opt in opts)
                               for tmask, opts in ties for known in [newK & tmask]):
                            out.append(G)
                    j += 1
    assert 0 in out and len(set(out)) == len(out)
    return newK, out

def run(n, seconds):
    start = monotonic()
    # Begin with the unique partial assignment from turn 2, not a zero-filled profile.
    K = (block(0,n-8146+1) | block(8146,n-8146+1) |
         block(4073,n-2*4073+1) | block(1031,n-8248+1) | block(7217,n-8248+1))
    states = [0]
    ties = []
    for s in range(n-8248+1):
        ix = [s+1031*j for j in range(9)]
        ties.append((sum(1 << k for k in ix),
                     [sum(v << k for k,v in zip(ix,b)) for b in patterns]))
    specs = {}
    for p0 in primerange(3000,8124):
        p = int(p0)
        a, r = divmod(n-3,p)
        if a not in (1,2) or (a == 2 and p >= 4073) or r+3 >= p:
            continue
        specs[p] = sum(block(j*p,r+4) for j in range(a+1))
    first = True
    while specs:
        p = 8123 if first else min(specs, key=lambda x: ((specs[x] & ~K).bit_count(),-x))
        first = False
        sup = specs.pop(p)
        d = (sup & ~K).bit_count()
        if d > 46 or (1 << ((d+1)//2))*len(states) > 90_000_000 or monotonic()-start > seconds:
            print("FRONTIER",n,"next",p,"free",d,"states",len(states),
                  "known",intervals(K),"one supports",[intervals(B) for B in states[:6]],flush=True)
            return
        prev = len(states)
        K, states = join(n,p,K,states,sup,ties)
        if d or len(states) != prev:
            print(n,p,"free",d,"matches",len(states),"all-zero-only",states==[0],flush=True)
        if n%2 and states == [0] and K >> (n//2) & 1:
            t = n//2
            while t >= 0 and K >> t & 1 and K >> (n-t) & 1:
                t -= 1
            if t < 0:
                print("CLOSED: complete constant",n,flush=True)
                return
            q = Fraction(t,n-t+1)
            bound = q/(1-q*q) + Fraction(2,n-2*t)*q*(1+q*q)/(1-q*q)**2
            if bound < 1:
                print("CLOSED",n,"T",t,"bound",bound,"forced zero",intervals(K),flush=True)
                return

for n in (8249,8251):
    run(n,125)
```
