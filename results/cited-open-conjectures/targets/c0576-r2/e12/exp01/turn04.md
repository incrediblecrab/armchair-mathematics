```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

E=255
def sub(x,y): return x&y==x
def rf(s):
    v={0}
    for i in range(1,8):
        if s>>(i-1)&1: v|={x^i for x in v}
    return min(3,len(v).bit_length()-1+bool(s&128))
rk=[s.bit_count()+rf(E^s)-3 for s in range(256)]
fl=[s for s in range(256) if all(rk[s|1<<i]>rk[s] for i in range(8) if not s>>i&1)]
P,L,R,H=[[s for s in fl if rk[s]==i] for i in range(1,5)]
hid={h:i+1 for i,h in enumerate(H)}
# The 168 Fano automorphisms fix point 8.
perms=[]
for x,y,z in __import__("itertools").permutations(range(1,8),3):
    if x^y==z: continue
    img=[(x if i&1 else 0)^(y if i&2 else 0)^(z if i&4 else 0) for i in range(1,8)]+[8]
    perms.append([sum(1<<(j-1) for i,j in enumerate(img) if f>>i&1) for f in range(256)])
def orbit(T):
    return {tuple(sorted(g[r] for r in T)) for g in perms}
branches=set([()]+[(r,) for r in R]+[(r,s) for r,s in combinations(R,2) if rk[r|s]==5])
reps=[]
while branches:
    T=min(branches,key=lambda t:(len(t),t))
    O=orbit(T)
    reps.append((T,len(O)))
    branches-=O

# At max hyperplane height 4 and max line height 1, any nonspanning
# heavy pair would demand 3+3>4+1 on [meet,join]. Thus the heavy
# triples S are pairwise spanning and |S|<=2. For these branches
# Q=35-4|S|-#{h: z_h=4, h contains no r in S}.
# We need only variables for the height-four hyperplanes counted here.
clauses=set()
def forbid(hs): clauses.add(tuple(sorted(-hid[h] for h in hs)))
for l in L:
    hs=[h for h in H if sub(l,h)]
    for T in combinations(hs,3):
        if all(x&y==l for x,y in combinations(T,2)):
            forbid(T) # 3(4-z_l)>8-z_l
for r in R:
    for T in combinations([h for h in H if sub(r,h)],4):
        forbid(T) # if counted, z_r<=2 and 4(4-z_r)>8-z_r
# Singleton interval: any k demanded hyperplanes whose remaining
# incidences have max multiplicity m must satisfy 4k<=8m.
before=len(clauses)
for p in P:
    hs=[h for h in H if sub(p,h) and h.bit_count()==4]
    for k in (3,5,7):
        for T in combinations(hs,k):
            if all(2*sum(bool(h&q) for h in T)<k for q in P if q!=p):
                forbid(T)
print("necessary forbidden sets",before,len(clauses),Counter(map(len,clauses)),flush=True)
rows=Counter()
for S,sz in reps:
    ids=[hid[h] for h in H if not any(sub(r,h) for r in S)]
    k=36-4*len(S)
    with Solver(name='g4',bootstrap_with=list(clauses)) as sol:
        sol.append_formula(CardEnc.atleast(ids,bound=k,top_id=len(H),encoding=EncType.totalizer).clauses)
        sat=sol.solve()
        if sat:
            mod=set(sol.get_model())
            ht=[h for h in H if hid[h] in ids and hid[h] in mod]
        rows[len(S),sat]+=sz
    print("S, orbit, target, allowed, packing relaxation",S,sz,k,len(ids),
          ("possible "+str(ht)) if sat else "UNSAT",flush=True)
print("labelled branch census",sorted(rows.items()))
```
