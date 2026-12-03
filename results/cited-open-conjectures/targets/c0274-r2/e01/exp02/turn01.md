```python
from itertools import combinations, product
from pysat.solvers import Solver

# Enumerate orientations of the original matroid, so the test need not
# guess which signed representative EM26 used.
E = tuple(range(8))
pairs = [(0,1), (2,3), (4,5), (6,7)]
nonbases = {tuple(sorted(pairs[i]+pairs[j])) for i,j in
            [(0,1),(0,2),(0,3),(1,2),(1,3)]}
bases = [b for b in combinations(E,4) if b not in nonbases]
idx = {b:i for i,b in enumerate(bases)}
n = len(bases)
def odd(s):
    return sum(a>b for a,b in combinations(s,2)) % 2

def chi(s):
    i = idx.get(tuple(sorted(s)))
    return 0 if i is None else (-1 if odd(s) else 1)*(1+i)

# Kill precisely the freedom of coordinate reorientations and global sign.
allbits = (1<<n)-1
gauge = {0, allbits}
for e in E:
    flip = sum(1<<i for i,b in enumerate(bases) if e in b)
    gauge |= {v^flip for v in gauge}
piv = 0
for i in range(n):
    if len({v & (piv | (1<<i)) for v in gauge}) > len({v & piv for v in gauge}):
        piv |= 1<<i
correction = {v & piv:v for v in gauge}
assert len(correction) == len(gauge)
def normalize(v):
    return v ^ correction[v & piv]

# Relabelings are used only to compress the output, not to assume that
# the unequal weights can be permuted in the determinant test.
perms = []
for ab,cd in product(range(2),repeat=2):
    dest = [ab,1-ab,2+cd,3-cd]
    for swaps in product(range(2),repeat=4):
        p = tuple(2*dest[e//2]+((e%2)^swaps[e//2]) for e in E)
        imgs = [tuple(p[e] for e in b) for b in bases]
        pos = [idx[tuple(sorted(s))] for s in imgs]
        neg = sum(1<<j for j,s in zip(pos,imgs) if odd(s))
        perms.append((pos,neg))
def orbit(v):
    ones = [i for i in range(n) if v>>i & 1]
    return {normalize(neg ^ sum(1<<pos[i] for i in ones)) for pos,neg in perms}

with Solver(name='g3') as sol:
    for i in range(n):
        if piv>>i & 1:
            sol.add_clause([i+1])
    aux = n
    for I in combinations(E,2):
        for a,b,c,d in combinations([e for e in E if e not in I],4):
            terms = []
            for u,v,w,x,sgn in [(a,b,c,d,1),(a,c,b,d,-1),(a,d,b,c,1)]:
                h,k = chi(I+(u,v)),chi(I+(w,x))
                if not (h and k):
                    continue
                aux += 1
                z = aux
                for clause in ([-h,-k,z],[h,k,z],[-h,k,-z],[h,-k,-z]):
                    sol.add_clause(clause)
                terms.append(sgn*z)
            if terms:
                sol.add_clause(terms)
                sol.add_clause([-z for z in terms])
    reps = []
    total = 0
    while sol.solve():
        model = set(sol.get_model())
        v = sum(1<<i for i in range(n) if -(i+1) in model)
        O = orbit(v)
        reps.append((hex(min(O)),len(O)))
        total += len(O)
        for u in O:
            sol.add_clause([i+1 if u>>i & 1 else -(i+1) for i in range(n)])
    print("basis order: lexicographic 4-subsets excluding",sorted(nonbases))
    print("mask convention: bit i = 1 means negative on basis i, zero-based")
    print("gauge size:",len(gauge),"labeled reorientation classes:",total)
    print("orbit representatives (negative mask, orbit size):", sorted(reps))
```
