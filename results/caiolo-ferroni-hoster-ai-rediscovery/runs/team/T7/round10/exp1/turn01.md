```python
from itertools import combinations
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

first = [(1,6),(0,1),(2,3),(4,5),(2,4),(1,2)]
edges = first + [e for e in combinations(range(7), 2) if e != (0,6) and e not in first]
edgecols = [(1 << a) ^ (1 << b) for a,b in edges]
p, z = 1 << 21, 1 << 22

def rank(mask, cols):
    basis = {}
    while mask:
        b = mask & -mask
        mask ^= b
        v = cols[b.bit_length()-1]
        while v:
            k = v.bit_length()
            if k not in basis:
                basis[k] = v
                break
            v ^= basis[k]
    return len(basis)

def seed(extra):
    cols = edgecols + [extra]
    def kernel(u):
        return sum(1 << i for i,v in enumerate(cols) if (u & v).bit_count() % 2 == 0)
    top = (1 << len(cols)) - 1
    flats = {top}
    for u in range(1,64):  # functionals modulo the all-ones vector
        h = kernel(u)
        flats.update([f & h for f in flats])
    layers = [[] for _ in range(7)]
    for f in sorted(flats):
        layers[rank(f,cols)].append(f)
    P,S = kernel((1<<4)|(1<<5)),kernel(1<<6)
    assert P in layers[5] and S in layers[5]
    return layers,P,S

def extend(layers, bit, selected=()):
    sel = set(selected)
    assert sel <= set(layers[5])
    fours = set(layers[4])
    assert all((h & k) not in fours for h,k in combinations(sel,2))
    out = [[0]]
    for r in range(1,6):
        old = [f | bit if r == 5 and f in sel else f for f in layers[r]]
        lifted = [f | bit for f in layers[r-1]
                  if r != 5 or not any(f & h == f for h in sel)]
        out.append(sorted(old + lifted))
    out.append([layers[6][0] | bit])
    return out

# W takes the 32 flag f-numbers to the three gamma coefficients by Theorem 4.9.
W = np.zeros((32,3), dtype=np.int64)
for s in range(16):
    if s & (s << 1):
        continue
    t = 31 ^ s
    for u in range(32):
        if u & t == u:
            W[u,s.bit_count()] += (-1)**((u ^ t).bit_count())

def contributions(layers, coatoms):
    # flags[r][i,m] counts chains of rank mask m strictly below flat i of rank r.
    levels = [None] + [np.array(fs, dtype=np.int64) for fs in layers[1:5]]
    flags = [None]
    def below(uppers, r):
        uppers = np.array(uppers, dtype=np.int64)
        acc = np.ones((len(uppers), 1 << (r-1)), dtype=np.int64)
        for k in range(1,r):
            inc = ((uppers[:,None] & levels[k]) == levels[k]).astype(np.int64)
            acc[:,1<<(k-1):1<<k] = inc @ flags[k]
        return acc
    for r in range(1,5):
        flags.append(below(levels[r],r))
    fixed = (below(layers[6],5) @ W[:16])[0]
    rows = below(coatoms,5) @ W[16:]
    return fixed, dict(zip(coatoms,rows))

def gamma(layers):
    fixed, rows = contributions(layers,layers[5])
    return tuple(map(int,fixed + sum(rows.values())))

target = (800,12546,15416)
extra = sum(1<<i for i in [0,1,2,4])
layers,P,S = seed(extra)
print("vertex-coordinate seed:", gamma(layers), flush=True)
if gamma(layers) != target:
    extra = edgecols[0] ^ edgecols[1] ^ edgecols[2] ^ edgecols[4]
    layers,P,S = seed(extra)
    print("tree-coordinate seed:", gamma(layers), flush=True)
assert gamma(layers) == target
print("extra vertex mask",extra,"P,S masks",P,S,"seed layers",list(map(len,layers)))

def score(g):
    a,b,c = map(int,g)
    return 81*a - 9*b + c

def branch(name, firstH, forced):
    one = extend(layers,p,[firstH])
    free = extend(one,z)
    hs,fs = one[5],one[4]
    fourset = set(fs)
    assert forced in hs
    fixed,row = contributions(free,free[5] + [h|z for h in hs])
    base = fixed + sum(row[h] for h in free[5])
    delta = {h:row[h|z]-row[h]-sum(row[f|z] for f in fs if f & h == f) for h in hs}
    g = base + delta[forced]
    assert tuple(g) == gamma(extend(one,z,[forced]))
    eligible = [h for h in hs if h != forced and h & forced not in fourset]
    positive = [h for h in eligible if score(delta[h]) > 0]
    positive.sort(key=lambda h:(-score(delta[h]),h))
    w = [score(delta[h]) for h in positive]
    n = len(w)
    print("\n",name,"one layers",list(map(len,one)),"one gamma",gamma(one),
          "free gamma",tuple(map(int,base)),"forced gamma",tuple(map(int,g)),
          "forced L",score(g),"eligible",len(eligible),"positive",n, flush=True)
    if not n:
        print("sharp maximum",score(g))
        return
    adj = [{j for j,k in enumerate(positive) if i!=j and (h & k) in fourset}
           for i,h in enumerate(positive)]
    def cert(cliques):
        for c in cliques:
            assert all(j in adj[i] for i,j in combinations(c,2))
    partition = []
    for i in range(n):
        for c in partition:
            if all(j in adj[i] for j in c):
                c.append(i)
                break
        else:
            partition.append([i])
    cert(partition)
    greedy = []
    for i in range(n):
        if not any(j in adj[i] for j in greedy):
            greedy.append(i)
    print("greedy feasible L",score(g)+sum(w[i] for i in greedy),
          "sum-positive UB",score(g)+sum(w),
          "clique partition UB",score(g)+sum(max(w[i] for i in c) for c in partition),
          "cliques",len(partition), flush=True)
    cliques = {tuple(i for i,h in enumerate(positive) if f & h == f) for f in fs}
    cliques.update(tuple(c) for c in partition)
    cliques.update((i,) for i in range(n))
    cliques = sorted(c for c in cliques if c)
    cert(cliques)
    mat = np.zeros((len(cliques),n),dtype=np.int64)
    for k,c in enumerate(cliques):
        mat[k,list(c)] = 1
    lp = linprog(-np.array(w), A_ub=mat, b_ub=np.ones(len(mat)), bounds=(0,None),method="highs")
    assert lp.success
    den = 10**6
    y = [max(0,round(-v*den)) for v in lp.ineqlin.marginals]
    coverage = [0]*n
    for v,c in zip(y,cliques):
        for i in c:
            coverage[i] += v
    dual = sum(y) + sum(max(0,den*wi-cover) for wi,cover in zip(w,coverage))
    ub = score(g) + dual//den
    print("verified rational clique UB numerator/den",score(g)*den+dual,den,"integer UB",ub,flush=True)
    sol = milp(-np.array(w,dtype=float), integrality=np.ones(n),
               bounds=Bounds(0,1), constraints=LinearConstraint(mat,-np.inf,1),
               options={"time_limit":12,"mip_rel_gap":0.0})
    chosen = greedy if sol.x is None else [i for i,x in enumerate(sol.x) if x>0.5]
    assert all(j not in adj[i] for i,j in combinations(chosen,2))
    selected = [forced] + [positive[i] for i in chosen]
    exactg = tuple(map(int,base + sum(delta[h] for h in selected)))
    assert exactg == gamma(extend(one,z,selected))
    a,b,c = exactg
    print("feasible L",score(exactg),"gamma",exactg,"D",b*b-4*a*c,
          "solver status",sol.status,"exact UB gap",ub-score(exactg),
          "selected masks",selected,flush=True)

branch("p on P, z on S",P,S)
branch("p on S, z on P",S,P)
```
