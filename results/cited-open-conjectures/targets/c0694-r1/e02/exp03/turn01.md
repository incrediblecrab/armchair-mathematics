```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from time import monotonic
from tempfile import mkdtemp
import os, pickle

V = tuple(range(16))                 # 8*b + x; alpha^3 = alpha + 1
def mulalpha(x):
    return ((x << 1) ^ (11 if x & 4 else 0)) & 7
powers = [1]
for _ in range(6):
    powers.append(mulalpha(powers[-1]))
lin = list(V)
G = []
for k in range(7):
    G.extend(tuple(x ^ t for x in lin) for t in V)
    lin = [(x & 8) | mulalpha(x & 7) for x in lin]
assert len(set(G)) == 112 and lin == list(V)
def rot(c):
    i = c.index(min(c))
    return c[i:] + c[:i]
def orbits(k):
    index, reps, raw = {}, [], []
    for S in combinations(V,k):
        if any(a^b^c^d == 0 for a,b,c,d in combinations(S,4)):
            continue
        for tail in permutations(S[1:]):
            c = S[:1] + tail
            if c in index:
                continue
            orb = [rot(tuple(g[i] for i in c)) for g in G]
            assert len(set(orb)) == 112
            index.update(dict.fromkeys(orb,len(reps)))
            reps.append(c)
            raw.extend(orb)
    return index,reps,raw

ri,rr,_ = orbits(4)
ci,cr,raw = orbits(5)
m,n = len(rr),len(cr)
assert (m,n,len(ri),len(ci)) == (90,576,10080,64512)
faces = [[ri[rot(c[:k]+c[k+1:])] for k in range(5)] for c in cr]
assert set(Counter(i for f in faces for i in f).values()) == {32}
P = np.tile(np.arange(16,dtype=np.uint8),(len(raw),1))
for j,c in enumerate(raw):
    P[j,list(c)] = c[1:]+c[:1]
bad = set()
distpairs = set()
for i in range(n):
    close = np.flatnonzero(np.count_nonzero(P != P[112*i],axis=1)<5)
    for k in close:
        if k != 112*i:
            j = int(k)//112
            if i == j: bad.add(i)
            else: distpairs.add(tuple(sorted((i,j))))
dup = {i for i,f in enumerate(faces) if len(set(f))<5}
print("matrix",m,n,"row and column sums",32,5,"repeated-row columns",len(dup),
      "internal Hamming conflicts",len(bad),"cross-column distance pairs",len(distpairs),flush=True)
bad |= dup
byrow = [[j for j,f in enumerate(faces) if i in f] for i in range(m)]
pairs = distpairs | {p for row in byrow for p in combinations(row,2)}
square = [0]*8
for k,x in enumerate(powers):
    square[x] = powers[2*k%7]
frob = [ci[rot(tuple((v&8)|square[v&7] for v in c))] for c in cr]
inv = [ci[rot(c[::-1])] for c in cr]
folder = mkdtemp(prefix="s16-local-")
with open(os.path.join(folder,"matrix.pkl"),"wb") as file:
    pickle.dump((rr,cr,faces,bad,pairs,frob,inv),file)
print("matrix cache",folder,flush=True)

# Extra symmetries are optional search accelerators for the seed only.
# An UNSAT result for the unrestricted pass does not use either accelerator.
def search(gens,name,budget):
    ids,blocks = {},[]
    for i in range(n):
        if i in ids: continue
        b,queue = {i},[i]
        while queue:
            k = queue.pop()
            for g in gens:
                j = g[k]
                if j not in b:
                    b.add(j);queue.append(j)
        blocks.append(sorted(b))
        ids.update(dict.fromkeys(b,len(blocks)))
    units = {ids[i] for i in bad}
    neg = set()
    for i,j in pairs:
        x,y = ids[i],ids[j]
        if x == y: units.add(x)
        else: neg.add((min(x,y),max(x,y)))
    clauses = [[-x] for x in sorted(units)]
    clauses += [[-x,-y] for x,y in sorted(neg) if x not in units and y not in units]
    clauses += [list(t) for t in sorted({tuple(sorted({ids[i] for i in row}-units)) for row in byrow})]
    with Solver(name="cadical195",bootstrap_with=clauses) as solver:
        solver.conf_budget(budget)
        start = monotonic()
        result = solver.solve_limited()
        print(name,"SAT result",result,"blocks",len(blocks),"disabled",len(units),
              "conflicts",solver.accum_stats()["conflicts"],"seconds",round(monotonic()-start,2),flush=True)
        if result is not True: return None
        pos = set(v for v in solver.get_model() if v>0)
    seed = [i for i in range(n) if ids[i] in pos]
    assert len(seed)==18 and sorted(x for i in seed for x in faces[i])==list(range(90))
    assert not bad.intersection(seed) and not any(p in pairs for p in combinations(seed,2))
    E = np.concatenate([P[112*i:112*(i+1)] for i in seed])
    hist = Counter()
    for i in seed:
        hist.update(map(int,np.count_nonzero(E!=P[112*i],axis=1)))
    assert hist[0]==18 and all(hist[d]==0 for d in range(1,5))
    print("orbit representatives",[cr[i] for i in seed],flush=True)
    print("minimum distance",min(k for k in hist if k),"centers",len(E),"explicit four-cycle deletions",
          len({rot(c[:k]+c[k+1:]) for i in seed for c in raw[112*i:112*(i+1)] for k in range(5)}),flush=True)
    with open(os.path.join(folder,"seed.pkl"),"wb") as file: pickle.dump([cr[i] for i in seed],file)
    return seed

for gens,name,budget in [([frob,inv],"Frobenius+inversion",30000),([frob],"Frobenius",70000),
                         ([inv],"inversion",120000),([],"unrestricted 112-orbit seed",500000)]:
    if search(gens,name,budget) is not None: break
```
