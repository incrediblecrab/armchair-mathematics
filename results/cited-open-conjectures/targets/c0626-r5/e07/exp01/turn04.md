```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb
import numpy as np

E = np.eye(5, dtype=np.int16)
u = E[3] + E[4]
H = np.array([0*u, *E, *(u-E[i] for i in range(3))])
V = np.array(list(product(range(8), repeat=5)), dtype=np.int16)
par = (V % 2) @ (1 << np.arange(5))
def bits(mask):
    return int.from_bytes(np.packbits(mask, bitorder="little").tobytes(), "little")
parbits = [bits(par == p) for p in range(32)]
@lru_cache(None)
def annihilates(diff):
    return bits(((V @ np.array(diff)) % 8) == 0)
def matchings(ids):
    if not ids:
        yield ()
    else:
        a, *rest = ids
        for j,b in enumerate(rest):
            for m in matchings(rest[:j]+rest[j+1:]):
                yield ((a,b),)+m
def plane(k,l):
    return tuple(sorted((k,l,k^l)))
planes = sorted({plane(i,j) for i in range(1,32) for j in range(i+1,32)})
print("Six-fiber test, formal types distinguished; IDs 0..8 heavy, 9..11 light.")
for m in (0,6):
    T = np.array([*H,u,u,H[m]])
    p = (T%2) @ (1 << np.arange(5))
    ans = Counter()
    examples = {}
    annih = {(a,b):annihilates(tuple(map(int,(T[a]-T[b])%8)))
             for a in range(12) for b in range(a+1,12)}
    for pairs in matchings(list(range(12))):
        ds = {int(p[a]^p[b]) for a,b in pairs}-{0}
        ks = [K for K in planes if ds.issubset(K)]
        if not ks:
            continue
        mask = (1<<32768)-1
        for pair in pairs:
            mask &= annih[pair]
        rowpar = {j for j in range(1,32) if mask & parbits[j]}
        for K in ks:
            orth = [r for r in range(1,32)
                    if all((r&k).bit_count()%2==0 for k in K)]
            if not set(orth).issubset(rowpar):
                continue
            imgs = {min(int(p[a]),*(int(p[a])^k for k in K)) for a,b in pairs}
            n = len(imgs)
            ans[n] += 1
            if n not in examples:
                selected = []
                span = {0}
                for r in orth:
                    if r not in span:
                        rm = mask & parbits[r]
                        selected.append(tuple(map(int,V[(rm&-rm).bit_length()-1])))
                        span |= {z^r for z in span}
                examples[n] = (K,pairs,selected)
    print("medium ID",m,"(matching, kernel parity plane) counts by distinct parity fibers",
          sorted(ans.items()),"six-distinct example:", examples.get(6))

# Explicit first-template lift. Break both mod-8 coincidences by a nonzero
# multiple of 8 in the fiber kernel. The six quotient labels are unchanged.
v = E[0]-E[1]
T = np.array([*H, u, u+8*v, 8*v])
M = [38]+[63]*8+[31]*3
proj = np.array([[1,1,0,0,0],[0,0,1,1,0],[0,0,0,0,1]])
fib = defaultdict(list)
for i,x in enumerate(T):
    fib[tuple(map(int,(proj@x)%64))].append(i)
print("635-term lift:", dict(fib), "fiber sizes in formal types:", sorted(map(len,fib.values())))
assert len({tuple(x%64) for x in T})==12 and sum(M)==635

# Count indexed subsequences. For light counts b,c,a on u,u+8v,8v,
# L=b+c and h=8(a+c) mod 64. Write yi for counts on u-ei.
# The e1,e2,e3 counts are forced residues y1-h,y2+h,y3; both e4,e5
# counts are r=-L-sum(yi). Cache the exact weighted heavy counts.
C = [comb(63,j) for j in range(64)]
@lru_cache(None)
def partial(h):
    first = defaultdict(int)
    for i,j in product(range(64),repeat=2):
        x,y=(i-h)%64,(j+h)%64
        first[i+j,i+j+x+y] += C[i]*C[j]*C[x]*C[y]
    out = defaultdict(int)
    for (Y,t),w in first.items():
        for k in range(64):
            out[Y+k,t+2*k] += w*C[k]**2
    return tuple((Y,t,w) for (Y,t),w in out.items())
@lru_cache(None)
def heavy(h,L,t):
    return sum(w*C[r]**2 for Y,s,w in partial(h)
               if s+2*(r:=(-L-Y)%64)==t)
total=0
for b,c,a in product(range(32),repeat=3):
    L=b+c
    z=(L-a)%64
    if z<=38:
        total+=comb(31,b)*comb(31,c)*comb(31,a)*comb(38,z)*heavy(8*((a+c)%8),L,320-z-a-L)
print("Explicit lift indexed N320 =",total)
assert total>0
```
