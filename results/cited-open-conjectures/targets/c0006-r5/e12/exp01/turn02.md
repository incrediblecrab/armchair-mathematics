```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
from math import comb
import random
import numpy as np
from pysat.solvers import Solver
from pysat.card import ITotalizer

start = monotonic()
n = 37
E = list(combinations(range(n), 2))
T38 = {1:[36,37],2:[8,9],3:[9],4:[7,8,9,36,37],5:[7,8,9,10,36,37],
       31:[36,38],32:[36,37,38],33:[36,37]}
T39 = {1:[37,38],2:[8,9],3:[9],4:[7,8,9,37,38],5:[7,8,9,10,37,38],
       28:[34],31:[39],32:[37,39],33:[37,38,39],34:[37,38]}
copies = [set(range(28,35)), {31,32,33,34,35,36,39}]
seeds = defaultdict(list)
for N,T in [(38,T38),(39,T39)]:
    for S in combinations(range(1,N+1),N-n):
        if N == 39 and not all(c.intersection(S) for c in copies):
            continue
        v = [i for i in range(1,N+1) if i not in S]
        key = sum(1 << t for t,(i,j) in enumerate(E)
                  if (v[j]-v[i]>=6) ^ (v[j] in T.get(v[i],())))
        seeds[key].append((N,S))

def canonical(key):
    r = np.zeros((n,n),dtype=bool)
    for t,(i,j) in enumerate(E):
        r[i,j] = (key>>t)&1
    B = np.triu(~r,1)
    A = B
    for s in range(3,8):
        H = np.zeros_like(r)
        if s%2:
            H[:-1] = np.logical_or.accumulate(A[:0:-1], axis=0)[::-1]
        else:
            H[:,1:] = np.logical_or.accumulate(A[:,:-1], axis=1)
        A = B & H
        if s == 5: D = A.any(axis=1)
        if s == 6: F = A.any(axis=0)
    p5 = (r@r)@(r@r)
    p6 = p5@r
    assert not A.any() and not ((p6@r)&r).any()
    xcost = np.count_nonzero(p6 & F[:,None] & F)
    ar = np.arange(n)
    best = None
    for b in [-1, *np.flatnonzero(D)]:
        # b outside D, or infinity, cannot beat blue xy: its Y contains all D.
        Y = D if b == -1 else (ar<b) | (D & (ar>b))
        cost = xcost + np.count_nonzero(p6 & Y[:,None] & Y)
        if b != -1:
            cost += np.count_nonzero(p5 & F[:,None] & Y)
        if best is None or cost < best[0]:
            best = (cost,int(b),Y.copy())
    score,b,Y = best
    g = np.zeros((39,39),dtype=bool)
    g[1:-1,1:-1],g[0,1:-1],g[1:-1,-1],g[0,-1] = r,F,Y,b!=-1
    return score,b,g.tolist()

# Projection SAT: unconstrained endpoint colours, no AP7 anywhere, no MC7
# inside M. Each remaining red obstruction is charged once per type and
# ordered pair of middle endpoints, regardless of path multiplicity.
clauses = []
top = 0
def new():
    global top
    top += 1
    return top
e = {}
for i,j in E:
    e[i+1,j+1] = new()
for i,j in combinations(range(39),2):
    if (i,j) not in e: e[i,j] = new()
P = {(i,j):e[i+1,j+1] for i,j in E}
soft = []
for s in range(3,8):
    Q = {}
    for i in range(n):
        for j in range(i+s-1,n):
            v = new() if s<7 else -e[i+1,j+1]
            Q[i,j] = v
            for h in range(i+s-2,j):
                clauses.append([-P[i,h],-e[h+1,j+1],v])
            if s == 5:
                z = new()
                soft.append(z)
                clauses.append([-v,-e[0,i+1],-e[j+1,38],-e[0,38],z])
            if s == 6:
                for a,c in [(e[0,i+1],e[0,j+1]),(e[i+1,38],e[j+1,38])]:
                    z = new()
                    soft.append(z)
                    clauses.append([-v,-a,-c,z])
    P = Q

A = {ij:-v for ij,v in e.items()}
for s in range(3,8):
    H = {}
    for fixed in range(39):
        seq = ([(i,fixed) for i in range(fixed-1,-1,-1)] if s%2 else
               [(fixed,j) for j in range(fixed+1,39)])
        acc = None
        for ij in seq:
            if acc is not None:
                if s == 7:
                    clauses.append([-acc,e[ij]])
                else:
                    v = new()
                    H[ij] = v
                    clauses.append([-acc,e[ij],v])
            if ij in A:
                if acc is None:
                    acc = A[ij]
                else:
                    w = new()
                    clauses.extend([[-acc,w],[-A[ij],w]])
                    acc = w
    A = H

with ITotalizer(lits=soft,ubound=7,top_id=top) as ct:
    clauses.extend(ct.cnf.clauses)
    rhs = ct.rhs[:]
solver = Solver(name='g4',bootstrap_with=clauses)
print("SAT variables, clauses, distinct seeds",solver.nof_vars(),len(clauses),len(seeds),flush=True)

order = sorted(seeds,key=lambda k:(canonical(k)[0], seeds[k][0]))
lead = next(k for k in seeds if (38,(38,)) in seeds[k])
order.remove(lead)
order.insert(0,lead)
initial = lead ^ (1<<E.index((0,5)))
best,b,g = canonical(initial)
assert best == 7
record = (initial,lead,(),b,g)
stats = Counter()
tested = Counter()
printed = []
rng = random.Random(413)
stars = [sum(1<<t for t,ij in enumerate(E) if i in ij) for i in range(n)]
full = (1<<len(E))-1
def test(key,S,tag,budget):
    global best,record
    free = 0
    for i in S: free |= stars[i]
    fixed = full ^ free
    ass = [t+1 if (key>>t)&1 else -t-1 for t in range(len(E)) if (fixed>>t)&1]
    tested[tag] += 1
    while best and monotonic()-start < 249:
        q = best-1
        solver.conf_budget(budget)
        ok = solver.solve_limited(assumptions=[-rhs[q],*ass])
        stats[tag,q,str(ok)] += 1
        if ok is not True: return
        model = solver.get_model()
        ans = sum(1<<t for t in range(len(E)) if model[t]>0)
        assert not ((ans^key)&fixed)
        v,b,g = canonical(ans)
        assert v <= q
        best,record = v,(ans,key,S,b,g)
        print("improved",v,"parent/deletions",seeds[key][0],"free stars",
              tuple(i+1 for i in S),"changed middle edges",(ans^key).bit_count(),
              "xy/b","blue" if b<0 else b+1,flush=True)

# First test every unrestricted star at each seed, not just individual flips.
# Reserve time for simultaneous star changes, concentrating on the best seeds.
for key in order:
    if best==0 or monotonic()-start>145: break
    solver.set_phases([t+1 if key>>t&1 else -t-1 for t in range(len(E))])
    for i in range(n):
        test(key,(i,),"one star",1200)
        if best==0 or monotonic()-start>145: break

elite = order[:18]
for width in (2,3,5,8,12):
    if best==0 or monotonic()-start>248: break
    until = monotonic() + (248-(monotonic()-start)) / (5-(2,3,5,8,12).index(width))
    seen = set()
    while best and monotonic() < until:
        source = rng.choice([record[0], record[0], *elite[:4], rng.choice(elite)])
        if source not in seeds:
            seeds[source] = [("derived",())]
        # Include both boundary-biased and uniform samples.
        pool = list(range(n)) if rng.randrange(3)==0 else [*range(11),*range(26,37)]
        S = tuple(sorted(rng.sample(pool,width)))
        if (source,S) in seen: continue
        seen.add((source,S))
        solver.set_phases([t+1 if source>>t&1 else -t-1 for t in range(len(E))])
        test(source,S,f"{width} stars",1800)
solver.delete()
ans,key,S,b,g = record
print("queries",dict(tested),"outcomes by (neighbourhood, score cap, result)",dict(stats))
print("best",best,"middle bitmask (lex pairs, low bit first)",hex(ans),
      "red edges",sum(map(sum,g)),"xy/b","blue" if b<0 else b+1)
print("full [39] toggles from red iff j-i>=6:",
      {i+1:l for i in range(39) if (l:=[j+1 for j in range(i+1,39)
                                          if g[i][j]!=(j-i>=6)])},flush=True)
total=red=blue=0
for a,b,c,d,e,f,h in combinations(range(39),7):
    total+=1
    red+=g[a][b] and g[b][c] and g[c][d] and g[d][e] and g[e][f] and g[f][h] and g[a][h]
    blue+=not (g[a][h] or g[b][h] or g[b][f] or g[c][f] or g[c][e] or g[d][e])
print("direct septuples, MC7, AP7:",total,red,blue)
assert total==comb(39,7) and blue==0 and (red==0)==(best==0)
```
