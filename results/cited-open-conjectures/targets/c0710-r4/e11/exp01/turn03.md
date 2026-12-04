```python
from itertools import combinations
from functools import reduce
from operator import and_, or_
from math import gcd, isqrt
import numpy as np

def bits(c): return sum(1 << i for i in c)
def pack(a): return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")
def arr(c,k): return np.array([bits(t) for t in combinations(c,k)], dtype=np.uint64)
def pc(x):
    x = x - ((x >> 1) & np.uint64(0x5555555555555555))
    x = (x & np.uint64(0x3333333333333333)) + ((x >> 2) & np.uint64(0x3333333333333333))
    return (((x + (x >> 4)) & np.uint64(0x0f0f0f0f0f0f0f0f)) * np.uint64(0x0101010101010101)) >> 56

B = tuple(i for i in range(57) if isqrt(1+24*i)**2 == 1+24*i)
U = sorted(set(range(57))-set(B))
M = np.concatenate([(arr(B,k)[:,None] | arr(U,13-k)).ravel() for k in (10,11,12)])
for d in range(1,19):
    M = M[(M & (M>>d) & (M>>(2*d)) & (M>>(3*d))) == 0]
for k in range(12,4,-1):
    L = ((3*k-(2 if k%2 else 1))**2-1)//24
    for d in range(1,56//(k-1)+1):
        for s in range(57-(k-1)*d):
            if s>=d and s+(L-1)*d>56: continue
            M = M[pc(M & np.uint64(bits(range(s,min(57,s+L*d),d)))) < k]
old = [(0,1,2,31,53,55),(0,1,11,12,23,24),(0,2,24,26,53,55),(0,3,22,25,51,54),
       (0,1,3,13,53,54),(0,1,23,41,52,54),(0,1,2,12,53,55),(0,1,11,30,41,52)]
for S in old:
    for T in (S,tuple(S[-1]-x for x in S)):
        for d in range(1,56//S[-1]+1):
            for s in range(57-d*S[-1]):
                w = np.uint64(bits(s+d*x for x in T))
                M = M[(M&w)!=w]
M.sort()
assert len(M) == 64509
P = (7,11,13,17,19,23,29,31)
ALL = (1<<57)-1
at = [pack((M & np.uint64(1<<i)) != 0) for i in range(57)]
maps, fail = {}, {}
def make_maps(p):
    sq = {j*j%p for j in range(p)}
    g = next(i for i in range(1,p) if i not in sq)
    return [bits(j for j,(c,t) in enumerate((c,t) for c in (1,g) for t in range(p))
                 if c*(i+t)%p in sq) for i in range(57)]
for p in P:
    maps[p] = make_maps(p)
    fits = np.zeros(len(M),dtype=bool)
    for j in range(2*p):
        w = bits(i for i in range(57) if maps[p][i]>>j & 1)
        fits |= ((M & np.uint64(ALL^w)) == 0)
    fail[p] = pack(~fits)
unions = [reduce(or_,(fail[p] for j,p in enumerate(P) if j and m>>j&1),0)
          for m in range(256)]

# Include an exact single-prime witness for the leading split rank-(0,1) row.
S0 = (0,2,7,35,40,42)
c0 = reduce(and_,(at[i] for i in S0))
for p in (23,29):
    good_trans = reduce(and_,(maps[p][i] for i in S0))
    hits = c0 & fail[p]
    ex = int(M[(hits & -hits).bit_length()-1])
    print("split row:", S0, "p",p, "passing translate codes",
          [j for j in range(2*p) if good_trans>>j&1],
          "excluded",hits.bit_count(),"example",tuple(i for i in range(57) if ex>>i&1))
print("split row union, intersection:",
      (c0 & (fail[23]|fail[29])).bit_count(),(c0 & fail[23] & fail[29]).bit_count())

# Exact ranking above a score threshold, now without imposing symmetry.
# A prefix's containment count bounds the score of every extension.
cutoff = 250
order = sorted(range(57), key=lambda i:-at[i].bit_count())
rows = []
def search(prefix,start,c):
    need = 6-len(prefix)
    for j in range(start,58-need):
        i = order[j]
        b = c & at[i]
        total = b.bit_count()
        if total < cutoff: continue
        T = prefix+(i,)
        if need>1:
            search(T,j+1,b)
            continue
        S = tuple(sorted(T))
        ep = sb = 0
        for k,p in enumerate(P):
            if len({x%p for x in S}) != 6: continue
            if reduce(and_,(maps[p][x] for x in S)):
                if k: ep |= 1<<k
            else:
                sb |= 1<<k
        n = (b & unions[ep]).bit_count()
        if n>=cutoff:
            rows.append((n,S,ep,sb,total))
search((),0,(1<<len(M))-1)
rows.sort(key=lambda t:(-t[0],t[1]))
def shape(S):
    g = reduce(gcd,(x-S[0] for x in S))
    T = tuple((x-S[0])//g for x in S)
    return min(T,tuple(T[-1]-x for x in T[::-1]))
bench_shapes = {shape(s) for s in combinations(B,6)}
def prime_list(m): return tuple(p for k,p in enumerate(P) if m>>k&1)
def display(r):
    n,S,e,s,t = r
    return (n,S,prime_list(e),prime_list(s),t)
print("placements scoring at least",cutoff,":",len(rows),flush=True)
print("unrestricted leaders:",[display(r) for r in rows[:8]],flush=True)
clean = [r for r in rows if not r[3]]
print("no sextuple-only failure at tested good primes:",len(clean),
      "leaders:",[display(r) for r in clean[:6]],flush=True)
seen = set()
nonbench = []
for r in clean:
    sh = shape(r[1])
    if sh in bench_shapes or sh in seen: continue
    seen.add(sh)
    nonbench.append(r)
print("distinct non-benchmark shapes with no self-obstruction:",len(nonbench))
print("rank-descent shortlist (canonical shape, best score):",
      [(shape(r[1]),r[0]) for r in nonbench[:60]],flush=True)

# Extra diagnostic only; these additional primes do not contribute to any score.
extra = (37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113)
mp = {p:make_maps(p) for p in extra}
strong = [r for r in nonbench if all(len({x%p for x in r[1]})<6 or
          reduce(and_,(mp[p][x] for x in r[1])) for p in extra)]
print("also no sextuple-only failure through 113:",len(strong),
      [(shape(r[1]),r[0]) for r in strong[:30]])
```
