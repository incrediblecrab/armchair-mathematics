```python
from itertools import combinations, product
from collections import Counter
from math import comb, factorial
from fractions import Fraction
import numpy as np

def mask(xs):
    return sum(1 << x for x in xs)

def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b

lines = sorted(mask(T) for T in combinations(range(9), 3)
               if sum(p % 3 for p in T) % 3 == sum(p // 3 for p in T) % 3 == 0)
assert len(lines) == 12
pc = [s.bit_count() for s in range(512)]
U = np.arange(512)
v = np.zeros((1, 512), dtype=np.int8)
for line in lines:
    w = v.copy()
    for b in bits(line):
        np.maximum(w, v[:, U & ~b] + ((U & b) != 0), out=w)
    v = np.concatenate((v, w))
# v[s,u] is the maximum matching of line set s to row set u.
rank = v[:, 511 ^ U] + np.array(pc, dtype=np.int8)
size = np.array([s.bit_count() for s in range(4096)], dtype=np.int8)[:, None] + pc
basis = ((size == 9) & (rank == 9)).ravel()

def bit_images(perm):
    a = np.zeros(1 << len(perm), dtype=np.int32)
    for i, j in enumerate(perm):
        a[1 << i:2 << i] = a[:1 << i] | (1 << j)
    return a

pg, lg = [], []
for a,b,c,d in product(range(3), repeat=4):
    if (a*d-b*c) % 3 == 0:
        continue
    for u,vv in product(range(3), repeat=2):
        p = [((a*(i%3)+b*(i//3)+u) % 3) + 3*((c*(i%3)+d*(i//3)+vv) % 3)
             for i in range(9)]
        pi = bit_images(p)
        pg.append(pi)
        lg.append(bit_images([lines.index(int(pi[l])) for l in lines]) << 9)
pg, lg = np.stack(pg), np.stack(lg)
assert len(pg) == 432
seen = np.zeros_like(basis)
orbits = []
for r in np.flatnonzero(basis):
    if seen[r]:
        continue
    o = np.unique(pg[:,r & 511] | lg[:,r >> 9])
    assert basis[o].all() and not seen[o].any()
    seen[o] = True
    orbits.append((int(r), len(o)))
assert np.array_equal(seen, basis)
print("bases, orbits, orbit_size_histogram:", int(basis.sum()), len(orbits),
      sorted(Counter(n for _,n in orbits).items()), flush=True)

def closure_sizes(B):
    bs = list(bits(B))
    freq = [0]*512
    for j in range(21):
        e = 1 << j
        if B & e:
            s = 1 << bs.index(e)
        else:
            s = mask(i for i,b in enumerate(bs) if basis[(B ^ b) | e])
        assert s
        freq[s] += 1
    for b in bits(511):
        for i in range(512):
            if i & b:
                freq[i] += freq[i ^ b]
    assert freq[0] == 0 and freq[511] == 21
    return freq

intervals = [[] for _ in range(512)]
for j in range(1,512):
    i = j
    while i:
        i = (i-1) & j
        nxt = tuple(i | b for b in bits(j ^ i))
        intervals[j].append((i,len(nxt),nxt))

fac = [factorial(i) for i in range(22)]
choose = [[comb(i,j) if j <= i else 0 for j in range(22)] for i in range(22)]
ratio = [[fac[a-1]//fac[b] if b < a else 0 for b in range(22)] for a in range(22)]
# P_e is the gamma polynomial of 1+x+...+x^e.
P = [[(-1)**k * comb(e-k,k) for k in range(e//2+1)] for e in range(10)]

def local(B):
    cl = closure_sizes(B)
    # h[i] is the local gamma vector scaled by (21-cl[i])!.
    h = [[0]*((8-pc[i])//2+1) for i in range(511)] + [[1]]
    for j in range(511,0,-1):
        cj = cl[j]
        nj = 21-cj
        weights = [None]
        for e in range(1,pc[j]+1):
            p = P[e-1 if j == 511 else e]
            w = [0]*(len(p)+len(h[j])-1)
            for k,pk in enumerate(p):
                for l,hl in enumerate(h[j]):
                    w[k+l] += pk*hl
            weights.append(w if e % 2 else [-x for x in w])
        # u[i,j] is the probability that greedy choice on cl(j)\cl(i)
        # picks exactly j\i. Disjoint blocks of a flag use independent orders.
        # un[i] = (cl[j]-cl[i])! u[i,j]; condition on the first choice.
        un = [0]*512
        un[j] = 1
        for i,e,nxt in intervals[j]:
            a = cj-cl[i]
            row = ratio[a]
            un[i] = sum(row[cj-cl[k]]*un[k] for k in nxt)
            mult = choose[21-cl[i]][nj] * un[i]
            hi = h[i]
            for k,w in enumerate(weights[e]):
                hi[k] += mult*w
    return h[0]

def eval_scaled(g,p,q):
    return sum(x*p**i*q**(4-i) for i,x in enumerate(g))

total = [0]*5
bad = [0]*5
mins = [None]*3
min_orbit = [None]*3
nonpos_coeff_orbits = 0
for B,n in orbits:
    g = local(B)
    if B == 511:
        print("identity-basis local G:", [str(Fraction(a,fac[21])) for a in g], flush=True)
    total = [x+n*y for x,y in zip(total,g)]
    nonpos_coeff_orbits += int(min(g) <= 0)
    signed = [g[4]]
    for j,(p,q,sgn) in enumerate([(-3,1,-1),(-1,4,1),(-1,22,-1)]):
        a = sgn*eval_scaled(g,p,q)
        signed.append(a)
        den = eval_scaled(g,-p,q)
        if den > 0:
            f = Fraction(a,den)
            if mins[j] is None or f < mins[j]:
                mins[j],min_orbit[j] = f,B
    signed.append(g[0])
    for j,a in enumerate(signed):
        bad[j] += int(a <= 0)

print("nonpositive coefficient orbits:", nonpos_coeff_orbits)
print("non-strict orbit counts [leading,-G(-3),G(-1/4),-G(-1/22),constant]:", bad)
print("minimum signed separator ratios, attaining basis masks:",
      [(str(f),b) for f,b in zip(mins,min_orbit)])
print("orbit-weighted G:", [str(Fraction(x,fac[21])) for x in total])
flat_g = [45633,11664956,182440600,392414750,69493807]
assert total == [fac[21]*x for x in flat_g]
print("exact orbit-weighted equality with full flat inversion:", True)
```
