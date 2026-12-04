```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import lru_cache

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(A,m):
    return [s | (((m>>i)&1)<<len(A)) for i,s in enumerate(A)] + [m]

def pathcount(A,k):
    def f(i,r,d):
        opts = A[i]&r
        if d==1:
            return opts.bit_count()
        return sum(f(j,r&~A[i],d-1) for j in bits(opts))
    return sum(f(i,((1<<len(A))-1)^(1<<i),k-1) for i in range(len(A)))//2

# The only cross pattern from turn 8 not already cleared: K_{2,2}.
# Find every inclusion-minimal set of neutral incidence types necessary
# for a surviving touched component. Do not assume shared vertices absent:
# these test moves always keep at least one gateway occupied.
A = [12,12,3,3]
A = add(add(add(A,3),12),48)
for m in range(1,16):
    A = add(A,m)
assert pathcount(A,6)==0
C = [a|(1<<i) for i,a in enumerate(A)]
P = [p for p in combinations_with_replacement(range(7),2) if 4 in p or 5 in p]
idx = P.index((4,5))
M = [[P.index(q) for q in P if
      ((C[p[0]]>>q[0]&1 and C[p[1]]>>q[1]&1) or
       (C[p[0]]>>q[1]&1 and C[p[1]]>>q[0]&1))] for p in P]
S = [~(C[i]|C[j]) for i,j in P]
root = 1<<21
# Bit m-1 in the family encodes neutral incidence subset m, 1<=m<15.
@lru_cache(None)
def survives(fam):
    live = 15 | ((fam | (1<<14))<<7)
    W = [s&live for s in S]
    cache = {0:0}
    def dil(s):
        if s not in cache:
            b = s&-s
            cache[s] = dil(s^b)|C[b.bit_length()-1]
        return cache[s]
    while W[idx]&root:
        T = [dil(s) for s in W]
        R = W[:]
        for j,L in enumerate(M):
            for q in L:
                R[j] &= T[q]
        if R==W:
            return True
        W = R
    return False

surv = [s for s in range(1<<14) if survives(s)]
mini = [s for s in surv if all(not survives(s^(1<<i)) for i in bits(s))]
print("families_surviving",len(surv),"minimal",len(mini),
      "minimal_family_sizes",dict(Counter(s.bit_count() for s in mini)),flush=True)
perms = [(a,b,c,d) for a,b in [(0,1),(1,0)] for c,d in [(2,3),(3,2)]]
perms += [p[2:]+p[:2] for p in perms]
def image(s,p):
    return sum(1<<(sum(1<<p[j] for j in bits(i+1))-1) for i in bits(s))
reps = sorted({min(image(s,p) for p in perms) for s in mini})
print("orbit_representatives_incidence_types",[[i+1 for i in bits(s)] for s in reps],flush=True)

# For each minimal constellation, test whether an additional shared
# vertex z (neighbor of x AND y) can be the safe reply from s when both
# cops simultaneously move from (x,y) to any given opposite-side pair.
# z must see s. Its adjacencies to ALL other neutral representatives are
# free SAT variables. Clauses forbid every induced P6 containing z.
from pysat.solvers import Solver
def components(B,mask):
    while mask:
        c = t = mask&-mask
        while t:
            q = 0
            for i in bits(t):
                q |= B[i]
            t = q&mask&~c
            c |= t
        yield c
        mask ^= c

def clauses(B):
    cnf = []
    for S0 in combinations(range(len(B)),5):
        m = sum(1<<i for i in S0)
        if any((B[i]&m).bit_count()>2 for i in S0):
            continue
        parts = list(components(B,m))
        if len(parts)>2:
            continue
        ends = [[i for i in bits(t) if (B[i]&t).bit_count()<=1] for t in parts]
        for pp in product(*ends):
            cnf.append([-(i+1) if i in pp else i+1 for i in S0])
    return cnf

classes = Counter()
for f in reps:
    N = [15]+[i+1 for i in bits(f)]
    B = A[:0]+[12,12,3,3]
    B = add(add(add(B,3),12),48)
    for m in N:
        B = add(B,m)
    cnf = clauses(B)+[[5],[6],[-7],[8]]
    witnesses = []
    with Solver(name='g3',bootstrap_with=cnf) as sol:
        for i,j in product(range(2),range(2,4)):
            if sol.solve(assumptions=[-(1+i),-(1+j)]):
                z = sum(1<<(v-1) for v in sol.get_model() if v>0)
                assert pathcount(add(B,z),6)==0
                witnesses.append((i,j,z))
    classes[len(witnesses)] += 1
    print("minimal_types",N,"shared_escape_witnesses_(a,b,zmask)",witnesses,flush=True)
print("orbit_count_by_number_of_release_moves_admitting_shared_reply",dict(classes))
```
