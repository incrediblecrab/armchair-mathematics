```python
from itertools import product, permutations
from collections import Counter
import threading
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

q = 8
def spectrum(m):
    r = [0]*10
    r[0] = 1
    for b,n in enumerate(m):
        for _ in range(n):
            for i in range(9,0,-1):
                r[i] |= sum(1 << (j^b) for j in range(4) if r[i-1] >> j & 1)
    return r

# For even selections, each row is represented by five four-bit XOR sumsets.
# Discard dominated states: greater capacity and smaller sumsets are harder.
states = {}
for m in product(range(10),repeat=4):
    if sum(m)>9:
        continue
    r = tuple(spectrum(m)[::2])
    if r[4]&1:  # an 8-zero inside this row forces a 24-zero at length 47
        continue
    if r not in states or sum(m)>sum(states[r]):
        states[r]=m
states = [(sum(m),r,m) for r,m in states.items()]
states = sorted((s for s in states if not any(
    t!=s and t[0]>=s[0] and all((a&b)==a for a,b in zip(t[1],s[1]))
    for t in states)), reverse=True)
print("q8 nondominated even spectra by capacity:", sorted(Counter(s[0] for s in states).items()), flush=True)

pool = IDPool()
solver = Solver(name='cadical195')
cl = solver.add_clause
def var():
    return pool.id()
def atmost(xs,n):
    for c in CardEnc.atmost(xs,bound=n,vpool=pool,encoding=EncType.seqcounter).clauses:
        cl(c)
def attr(xs,flags):
    h = var()
    for x,f in zip(xs,flags):
        cl([-x,h if f else -h])
    cl([-h]+[x for x,f in zip(xs,flags) if f])
    cl([h]+[x for x,f in zip(xs,flags) if not f])
    return h

caps, picks, trees = [],[],[]
for v in range(8):
    xs = [var() for s in states]
    cl(xs)
    atmost(xs,1)
    picks.append(xs)
    caps.append([attr(xs,[s[0]>=k for s in states]) for k in range(1,10)])
    leaf = {}
    for y,b in product(range(5),range(4)):
        flags = [bool(s[1][y]>>b & 1) for s in states]
        if any(flags):
            key = (y, *(y*((v>>j)&1)%4 for j in range(3)), b)
            leaf[key] = attr(xs,flags)
    trees.append(leaf)
atmost([-h for row in caps for h in row],72-47)
# By a cube symmetry move a largest row to 0 and order its neighbors.
for i,j in [(0,v) for v in range(1,8)]+[(1,2),(2,4)]:
    for a,b in zip(caps[i],caps[j]):
        cl([-b,a])

def join(L,R):
    merged = {}
    for (n,a,b,c,s),u in L.items():
        for (m,d,e,f,t),v in R.items():
            if n+m>12:
                continue
            key = (n+m,(a+d)%4,(b+e)%4,(c+f)%4,s^t)
            if key not in merged:
                merged[key]=var()
            cl([-u,-v,merged[key]])
    return merged
while len(trees)>2:
    trees=[join(trees[i],trees[i+1]) for i in range(0,len(trees),2)]
for (n,a,b,c,s),h in trees[0].items():
    k = (12-n,-a%4,-b%4,-c%4,s)
    if k in trees[1]:
        cl([-h,-trees[1][k]])
print("even 24-zero exclusion CNF:",solver.nof_vars(),solver.nof_clauses(),flush=True)

# Stay within the sandbox deadline even if proving UNSAT is expensive.
solver.conf_budget(1800000)
ans=solver.solve_limited()
print("even-only countermodel exists:",ans,"stats:",solver.accum_stats(),flush=True)
if ans:
    model=set(solver.get_model())
    table=[list(next(st[2] for h,st in zip(xs,states) if h in model)) for xs in picks]
    while sum(map(sum,table))>47:
        row=next(row for row in table if sum(row))
        row[next(i for i,n in enumerate(row) if n)]-=1
    print("q8 even-resistant table (labels 0,1,2,3):",table)
    # Independent indexed count, including odd selections at a row;
    # dictionary keys are actual group coordinates and actual length.
    from math import comb
    dp={(0,0,0,0,0):1}
    for v,row in enumerate(table):
        for b,n in enumerate(row):
            if not n:
                continue
            nd={}
            for (k,i,j,l,t),w in dp.items():
                for x in range(min(n,24-k)+1):
                    h=(k+x,(i+x*(v&1))%8,(j+x*((v>>1)&1))%8,
                       (l+x*(v>>2))%8,t^(b if x%2 else 0))
                    nd[h]=nd.get(h,0)+w*comb(n,x)
            dp=nd
    print("exact indexed N8,N24:",dp.get((8,0,0,0,0),0),dp.get((24,0,0,0,0),0))
solver.delete()
```
