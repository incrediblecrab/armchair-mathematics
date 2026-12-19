```python
from itertools import product, permutations, combinations
from collections import Counter
import numpy as np

P = list(combinations(range(4), 2))
orbit_reps = [
    (-9,1,1,1,1,1,1), (-4,0,0,0,1,1,1), (1,-1,0,1,1,0,1),
    (5,-1,-1,-1,1,1,1), (5,-1,-1,0,1,0,0),
    (10,-1,-1,0,0,-1,1), (10,-1,-1,1,1,-1,-1)]
rows = np.array(sorted({(r[0],) + tuple(r[1+P.index(tuple(sorted((p[i],p[j]))))]
                                          for i,j in P)
                        for r in orbit_reps for p in permutations(range(4))}),
                dtype=np.int16)
assert len(rows) == 48

def bounds(L):
    return np.where(L%2, 0, 5-L//2), np.where(L%2, L//2, 5)

# Signature (even distance, odd distance, minimum overlap, maximum overlap).
# Distances >=13 and absent routes use sentinel 13 IN THEIR OWN parity slot.
def pareto(D):
    byprof = {}
    for e,o,l,h in D:
        byprof.setdefault((e,o), []).append((l,h))
    return {s:w for s,w in D.items() if not any(
        l >= s[2] and h <= s[3] and (l,h) != s[2:]
        for l,h in byprof[s[:2]])}

V = np.array(list(product(range(1,12), repeat=5)), dtype=np.int16)
a,b,c,d,e = V.T  # 02,03,12,13,23; missing 01 is the terminal pair
ok = np.ones(len(V),dtype=bool)
for s in (a+b+e,c+d+e,a+b+c+d):
    ok &= (s%2 == 0) | (s >= 13)
V = V[ok]
a,b,c,d,e = V.T
routes = np.array((a+c,b+d,a+e+d,b+e+c))
E,O = (np.minimum(13,np.where(routes%2 == parity,routes,13).min(axis=0))
       for parity in (0,1))
lo,hi = bounds(V)
L,H = np.zeros(len(V),dtype=np.int16), np.full(len(V),5,dtype=np.int16)
for C,t,*tail in rows:
    v = np.array(tail)
    rhs = C + lo @ np.minimum(v,0) + hi @ np.maximum(v,0)
    if t == 1: L = np.maximum(L,-rhs)
    elif t == -1: H = np.minimum(H,rhs)
    else: assert np.all(rhs >= 0), ("infeasible diamond",V[np.argmin(rhs)])
assert np.all(L <= H), ("empty diamond interval",V[np.argmax(L-H)])
sigs,idx = np.unique(np.column_stack((E,O,L,H)),axis=0,return_index=True)
D = pareto({tuple(map(int,s)):tuple(map(int,V[i])) for s,i in zip(sigs,idx)})
print("diamonds: raw, odd-girth-safe, unique signatures, retained:",
      11**5,len(V),len(sigs),len(D))

def series(S,T):
    out = {}
    for (e,o,l,h),w in S.items():
        for (f,p,u,v),z in T.items():
            # For fixed neighboring overlaps x,y, third overlap ranges
            # from max(0,x+y-5,4-x-y) to 5-|x-y|. Project over both intervals.
            key = (min(13,e+f,o+p), min(13,e+p,o+f),
                   max(0,l+u-5,4-h-v), 5-max(0,l-v,u-h))
            assert key[2] <= key[3]
            out.setdefault(key,w+z)
    return len(out),pareto(out)

T = {}
for r in range(1,12):
    l,h = bounds(np.int16(r))
    T[(r if r%2==0 else 13,r if r%2 else 13,int(l),int(h))] = (r,)
nDD,DD = series(D,D)
ncap,cap = series(DD,T)
print("double diamonds and caps, before/after last dominance pass:",
      (nDD,len(DD)),(ncap,len(cap)))
print("retained cap interval histogram:",sorted(Counter(s[2:] for s in cap).items()))

keys = sorted(cap)
E,O,L,H = np.array(keys,dtype=np.int16).T
both = (np.minimum(E[:,None]+E,O[:,None]+O),
        np.minimum(E[:,None]+O,O[:,None]+E))
dist = (E,O)
def safe(s,ds):
    return ds[1-(s%2)] + s >= 13

# Pair order 01,02,03,12,13,23. Diagonals 02 and 13 are independent caps.
rimrows = rows[:,[1,4,6,3]]   # cyclic rim order 01,12,23,30
neg,pos = np.minimum(0,rimrows),np.maximum(0,rimrows)
groups = {}
def term(t):
    return t*(H if t>0 else L)
for i,(t,u) in enumerate(rows[:,[2,5]]):
    groups.setdefault((int(t),int(u)),[]).append(i)
groupdata = [(idx,term(t)[:,None]+term(u)) for (t,u),idx in groups.items()]
checked = failures = orbitchecked = 0
witness = None
rimorbits = 0
for lens in product(range(1,12),repeat=4):
    rev = lens[::-1]
    orb = {v[i:]+v[:i] for i in range(4) for v in (lens,rev)}
    if lens != min(orb): continue
    a,b,c,d = lens
    s = sum(lens)
    if s%2 and s<13: continue
    rimorbits += 1
    # Four triangles and the two other Hamilton cycles.
    legal = ((safe(a+b,dist) & safe(c+d,dist))[:,None] &
             (safe(b+c,dist) & safe(d+a,dist))[None,:] &
             safe(a+c,both) & safe(b+d,both))
    q = int(legal.sum())
    orbitchecked += q
    checked += q*len(orb)
    if not q: continue
    l,h = bounds(np.array(lens,dtype=np.int16))
    constants = rows[:,0] + neg @ l + pos @ h
    feasible = np.ones_like(legal)
    for idx,contribution in groupdata:
        feasible &= contribution + constants[idx].min() >= 0
    bad = legal & ~feasible
    failures += int(bad.sum())*len(orb)
    if witness is None and np.any(bad):
        i,j = np.argwhere(bad)[0]
        witness = (lens,keys[i],keys[j],cap[keys[i]],cap[keys[j]])
print("legal rim orbits, legal reduced tests, labeled legal signature tests, labeled failures:",
      rimorbits,orbitchecked,checked,failures)
print("first obstruction (rim and two cap witnesses), if any:",witness)
```
