```python
from itertools import permutations
from collections import Counter
from math import factorial, prod, lcm
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

G = [tuple((-1 if m >> i & 1 else 1)*p[i] for i in range(4))
     for p in permutations(range(1,5)) for m in range(16)]
idx = {g:i for i,g in enumerate(G)}
def compose(g,h):
    return tuple((1 if j>0 else -1)*g[abs(j)-1] for j in h)
mul = np.array([[idx[compose(g,h)] for h in G] for g in G], dtype=np.uint16)
inv = np.argmax(mul == 0, axis=1)
conj = mul[mul, inv[:,None]]
def cycle_type(g):
    pos, neg, seen = [], [], set()
    for i in range(4):
        if i in seen: continue
        j, sign, n = i, 1, 0
        while j not in seen:
            seen.add(j)
            sign *= 1 if g[j]>0 else -1
            j = abs(g[j])-1
            n += 1
        (pos if sign==1 else neg).append(n)
    return tuple(sorted(pos)),tuple(sorted(neg))
types = list(dict.fromkeys(map(cycle_type,G)))
cl = np.array([types.index(cycle_type(g)) for g in G])
sizes = np.bincount(cl)
print("class order:", types, flush=True)

# Every subgroup is solvable (B4 is an extension of S4 by an elementary
# abelian 2-group), hence has a chain of normal extensions of index 2 or 3.
triv = np.array([0], dtype=np.uint16)
queue = [(triv, ())]
seen = {triv.tobytes()}
columns = {}
for H, gens in queue:
    counts = np.bincount(cl[H], minlength=len(types))
    den = len(H)*sizes
    assert np.all(384*counts % den == 0)
    col = tuple(map(int,384*counts//den))
    columns.setdefault(col,gens)
    member = np.zeros(384,dtype=bool)
    member[H] = True
    normal = np.flatnonzero(np.all(member[conj[:,list(gens)]],axis=1))
    visited = member.copy()
    for x in normal:
        if visited[x]: continue
        Hx = mul[H,x]
        visited[Hx] = True
        xx = mul[x,x]
        if member[xx]:
            K = np.sort(np.concatenate([H,Hx]))
        elif member[mul[x,xx]]:
            K = np.sort(np.concatenate([H,Hx,mul[H,xx]]))
            visited[mul[H,xx]] = True
        else:
            continue
        if K.tobytes() in seen: continue
        seen.update(row.tobytes() for row in np.sort(conj[:,K],axis=1))
        queue.append((K,gens+(int(x),)))
A = np.array(list(columns),dtype=np.int64).T
reps = list(columns.values())
print("subgroups, conjugacy classes, distinct orbit characters:",
      len(seen),len(queue),len(columns),flush=True)

def volume(s,a):
    return tuple(factorial(s*len(p))*(2*a)**(s*len(p))*2**(s*len(n))*prod(p)**s
                 // (2 if any(i%2 for i in p) else 1) for p,n in types)

def separate(v):
    res = linprog(np.array(v,dtype=float), A_ub=-A.T, b_ub=np.zeros(A.shape[1]),
                  bounds=[(-1,1)]*len(v), method="highs")
    if res.success and res.fun < -1e-6:
        for lim in [100,10000,1000000]:
            f = [Fraction(float(t)).limit_denominator(lim) for t in res.x]
            d = lcm(*(x.denominator for x in f))
            w = [int(x*d) for x in f]
            m = min(sum(i*j for i,j in zip(w,col)) for col in columns)
            val = sum(i*j for i,j in zip(w,v))
            if m>=0 and val<0:
                return w,m,val

def test(s,a):
    v = volume(s,a)
    print("s,a =",s,a,"volume =",v,flush=True)
    keep = np.flatnonzero(np.all(A<=np.array(v)[:,None],axis=0))
    M = A[:,keep]
    res = milp(np.zeros(len(keep)), integrality=np.ones(len(keep)),
               bounds=Bounds(0,np.inf), constraints=LinearConstraint(M,v,v),
               options={"time_limit":12.0,"mip_rel_gap":0.0})
    if res.x is not None:
        z = [round(x) for x in res.x]
        if min(z)>=0 and all(sum(int(c)*x for c,x in zip(row,z))==t
                             for row,t in zip(M,v)):
            print("exact orbit decomposition (multiplicity, signed-image generators):",
                  [(x,[G[j] for j in reps[k]]) for k,x in zip(keep,z) if x],flush=True)
            return
    print("MILP status",res.status,res.message,"exact separating inequality:",
          separate(v),flush=True)

for s,a in [(1,2),(1,4),(1,1),(1,3),(2,1),(2,2)]:
    test(s,a)
```
