```python
from itertools import combinations
from math import comb
import numpy as np
import sympy as sp

# Rebuild a packing with three restriction types directly from its bases.
# Labels 1 and 2 are the base labels; several prescribed singletons use label 3.
m = (2, 2, 2, 3, 3, 3)
pack = ((-1,-1,-1,-1,3,3), (0,2,-1,-1,-1,-1),
        (-1,1,2,3,-1,-1), (1,-1,1,2,-1,-1))
offset = [sum(m[:i]) for i in range(6)]
line = [((1 << n)-1) << o for n,o in zip(m,offset)]
def encode(f):
    return sum(L if a == -1 else (1 << (o+a-1)) if a else 0
               for a,L,o in zip(f,line,offset))
def prk(s):
    return sum(min(2,(s & L).bit_count()) for L in line)
fs = list(map(encode,pack))
assert all(prk(f & g) <= 7 for f,g in combinations(fs,2))
n = sum(m)
N = 1 << n
pop = np.array([s.bit_count() for s in range(N)], dtype=np.int16)
bases = [int(s) for s in np.flatnonzero(pop == 9)
         if prk(int(s)) == 9 and all(int(s) & ~f for f in fs)]
indep = np.zeros(N, dtype=bool)
for b in bases:
    s = b
    while s:
        indep[s] = True
        s = (s-1) & b
indep[0] = True
r = np.where(indep,pop,0)
for i in range(n):
    v = r.reshape(-1,2,1 << i)
    np.maximum(v[:,0],v[:,1],out=v[:,1])
flat = np.ones(N,dtype=bool)
for i in range(n):
    v = r.reshape(-1,2,1 << i)
    flat.reshape(-1,2,1 << i)[:,0] &= v[:,0] < v[:,1]
assert all(flat[f] and r[f] == 8 for f in fs)
print("BASES",len(bases),"FLATS BY RANK",np.bincount(r[flat]).tolist(),flush=True)

# For fixed flat s, summing (-1)^|A| over A with cl(s union A)=u
# gives mu(s,u) by Mobius inversion. The subset zeta transform hence
# gives chi^rev(s,t)(x) for every flat t above s. Apply the right-hand
# incidence inverse H*(0,t) = sum_{s<t} H*(0,s) B(s,t).
X = np.arange(0,-9,-1,dtype=np.int64)
powers = np.vstack([X**i for i in range(10)])
parity = np.where(pop % 2, -1, 1).astype(np.int64)
# Every intermediate zeta entry is bounded by 2^n * 8^9.
assert N*8**9 < 2**63
H = np.zeros((N,9),dtype=object)
H[0] = 1
for s0 in np.flatnonzero(flat)[:-1]:
    s = int(s0)
    cube = np.array([s],dtype=np.int32)
    for i in range(n):
        if not (s >> i) & 1:
            cube = np.concatenate((cube,cube+(1 << i)))
    vals = powers[r[cube]-r[s]] * parity[:len(cube),None]
    step = 1
    while step < len(cube):
        v = vals.reshape(-1,2,step,len(X))
        v[:,1] += v[:,0]
        step *= 2
    take = np.flatnonzero(flat[cube])[1:]
    ts = cube[take]
    z = vals[take] * np.where((r[ts]-r[s])%2,-1,1)[:,None]
    assert not np.any(z % (X-1))
    H[ts] += (z // (X-1)).astype(object)*H[s]

x = sp.Symbol("x")
p = sp.Poly(sp.interpolate(list(zip(map(int,X),map(int,H[-1]))),x),x,domain=sp.ZZ)
h = [int(p.nth(i)) for i in range(9)]
assert h == h[::-1]
g = []
for i in range(5):
    g.append(h[i]-sum(c*comb(8-2*j,i-j) for j,c in enumerate(g)))

# Independently compare to the flag-table sum. There are three enlarged
# lines in P, and respectively 1,3,2,2 enlarged whole lines in the merges.
rows0 = [(165,63722,1239001,3127382,631621),(120,37367,650753,1512086,284648),
         (84,21391,335767,722294,127516),(56,11891,169708,340347,56716)]
rows2 = [(-9,-3980,-85343,-233367,-50521),(-8,-2717,-50666,-124485,-24568)]
rows3 = [(-1,-494,-11616,-34304,-7936),(-1,-367,-7344,-19136,-3968),
         (-1,-272,-4620,-10628,-1984),(-1,-201,-2891,-5878,-992)]
flag_g = [sum(comb(k,j)*rows[j][i] for rows,k in
              [(rows0,3),(rows2,1),(rows3,3),(rows3,2),(rows3,2)]
              for j in range(k+1)) for i in range(5)]
assert flag_g == g
def variations(signs):
    a = [z for z in signs if z]
    return sum(u != v for u,v in zip(a,a[1:]))
seq = p.sqf_part().sturm()
print("DIRECT H ASCENDING",h)
print("DIRECT GAMMA = FLAG GAMMA", g)
print("H SQF DEGREE AND STURM VARIATIONS", seq[0].degree(),
      variations([sp.sign(q.LC())*(-1)**q.degree() for q in seq]),
      variations([sp.sign(q.nth(0)) for q in seq]))
```
