```python
from itertools import combinations, permutations, product
from time import monotonic
import numpy as np
from pysat.solvers import Solver

# Exhaust all 4^15 templates with the same separating square. Class 4
# means any length >=4: it cannot occur on a 3- or 5-cycle, and every
# two 2-subsets of [5] are joined by walks of both lengths 4 and 5.
start = monotonic()
def edge(i,j):
    i,j = sorted((i,j))
    return 6*(j-i-1)+i%6

square = {edge(1,2):1, edge(2,3):1, edge(1,3):2}
free = [e for e in range(18) if e not in square]
sets = [sum(1<<p for p in t) for t in combinations(range(5),2)]
adj = np.array([[not (a&b) for b in sets] for a in sets],dtype=int)
for n in (1,2,3,4,5):
    relation = np.linalg.matrix_power(adj,n)>0
    expected = [[(n>=4 or ((a&b).bit_count()<=n//2 if n%2 else
                             (a&b).bit_count()>=2-n//2)) for b in sets] for a in sets]
    assert np.array_equal(relation,expected)

# Enumerate integral six-bag diagonal witnesses, not merely strictly
# six-periodic colorings: the palette may be permuted after each period.
# Normalize terminal 1 to 00011 and 2 to 01100. Terminal 3 then has
# exactly two inequivalent choices (equals 1, or shares one color).
ps = list(permutations(range(5)))
imgs = np.array([[sum(1<<p[t] for t in range(5) if a>>t&1)
                  for p in ps] for a in range(32)],dtype=np.uint8)
pop = np.array([a.bit_count() for a in range(32)],dtype=np.uint8)
a0,a4,a5 = np.array(list(product(sets,repeat=3)),dtype=np.uint8).T
def col(a):
    return np.broadcast_to(np.asarray(a,dtype=np.uint8),(1000,))[:,None]
codes = set()
for a3 in (3,17):
    A = [col(x) for x in (a0,3,12,a3,a4,a5)]
    A.extend(imgs[a[:,0]] for a in A[:3])
    code = np.zeros((1000,120),dtype=np.int32)
    for e in reversed(free):
        d,i = divmod(e,6)
        code = 3*code+pop[A[i]&A[i+d+1]]
    codes.update(map(int,np.unique(code)))
print("normalized integral witnesses:",240000,"distinct overlap profiles:",len(codes),flush=True)

# Exactly one length per template entry. Fifth Boolean says odd short
# length (1 or 3). It is precisely what forbids endpoint overlap 2.
def var(e,n):
    return 5*e+n
S = Solver(name="glucose4")
for e in range(18):
    vs = [var(e,n) for n in range(1,5)]
    S.add_clause(vs)
    for a,b in combinations(vs,2):
        S.add_clause([-a,-b])
    o = var(e,5)
    S.add_clause([-vs[0],o]); S.add_clause([-vs[2],o])
    S.add_clause([-o,vs[0],vs[2]])
for e,n in square.items():
    S.add_clause([var(e,n)])

# Exclude exactly the periodic chains having an odd cycle shorter than 7.
# A short subdivided cycle projects to a simple base cycle on <=5
# vertices. Its minimum terminal can be translated to a residue 0..5.
words = set()
def dfs(path):
    s,v = path[0],path[-1]
    if len(path)>=3 and v-s<=3 and path[1]<v:
        words.add(tuple(sorted(edge(i,j) for i,j in zip(path,path[1:]+[s]))))
    if len(path)<5:
        for u in range(max(s+1,v-3),v+4):
            if u not in path:
                dfs(path+[u])
for s in range(6):
    dfs([s])
bad = set()
for w in words:
    for ns in product(range(1,4),repeat=len(w)):
        if sum(ns) not in (3,5):
            continue
        ass = dict(zip(w,ns))
        if any(ass[e]!=n for e,n in zip(w,ns)):
            continue
        if any(e in square and square[e]!=n for e,n in ass.items()):
            continue
        bad.add(tuple(sorted(-var(e,n) for e,n in ass.items() if e not in square)))
for clause in bad:
    S.add_clause(clause)
assert S.solve()
print("base cycle signatures:",len(words),"short odd exclusions:",len(bad),flush=True)

# Ask for an eligible template defeated by EVERY integral diagonal
# witness. Each exclusion clause says some edge rejects this witness.
for code in sorted(codes):
    clause = []
    for e in free:
        code,r = divmod(code,3)
        clause.append(var(e,(2,1,5)[r]))
    S.add_clause(clause)
print("solving exhaustive coverage question",flush=True)
for it in range(12):
    if not S.solve():
        print("UNSAT: no further eligible template lacks an integral diagonal",
              "previous exceptions:",it,flush=True)
        break
    pos = set(S.get_model())
    L = [next(n for n in range(1,5) if var(e,n) in pos) for e in range(18)]
    print("eligible but no integral diagonal:",L,flush=True)
    S.add_clause([-var(e,L[e]) for e in free])
print("solver counters:",S.accum_stats(),"seconds:",round(monotonic()-start,2))
S.delete()
```
