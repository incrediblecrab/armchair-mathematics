```python
from itertools import permutations, product, combinations
from collections import Counter
from fractions import Fraction
from math import lcm, gcd
import numpy as np
from scipy.optimize import linprog

# Exact rooted census for a relaxation of the failed-clean-pair conditions.
# Keep all true gap rows except d. Replace row d by clean(d)-hole(d).
# Any all-strict graph satisfies these relaxed inequalities at some d.
# Infeasibility is counted ONLY after verifying an integer left dual.
def bit_indices(x):
    while x:
        z = x & -x
        yield z.bit_length()-1
        x -= z

def relabel_orbits(m):
    perms = list(permutations(range(m)))
    lookup = [{S: sum(1 << p[j] for j in bit_indices(S)) for S in range(1<<m)}
              for p in perms]
    pairs = list(combinations(range(m), 2))
    seen = set()
    for edges in product(range(3), repeat=len(pairs)):
        A = [0]*m
        for (i,j),k in zip(pairs,edges):
            if k == 1: A[i] |= 1<<j
            if k == 2: A[j] |= 1<<i
        key = tuple(A)
        if key in seen: continue
        orb = set()
        for p,D in zip(perms,lookup):
            B = [0]*m
            for i,a in enumerate(A): B[p[i]] = D[a]
            orb.add(tuple(B))
        seen.update(orb)
        yield key,len(orb)
    assert len(seen)==3**len(pairs)

def matrices(F):
    n = len(F)
    R = F.copy()
    for i,f in enumerate(F):
        for j in bit_indices(f): R[i] |= F[j]
    c = sum(1<<s for s in bit_indices(F[0]) if not R[s]&1)
    pred = sum(1<<i for i,f in enumerate(F) if f&1)
    h = R[0] & ~(pred | F[0])
    rows = [[((c>>j)&1)-((h>>j)&1) for j in range(n)]]
    rows.extend([[2*((F[i]>>j)&1)-((R[i]>>j)&1) for j in range(n)] for i in range(1,n)])
    return rows,c,h

def integerize(v):
    a = [Fraction(float(t)).limit_denominator(100000) for t in v]
    L = lcm(*(x.denominator for x in a))
    z = [int(x*L) for x in a]
    g = gcd(*z)
    return [x//g for x in z] if g else z

def test_outgoing(F,w,s):
    live = [i for i in range(len(F)) if i not in (0,s)]
    H = [{j for j in live if F[i]>>j&1} for i in range(len(F))]
    def cover(O): return O.union(*(H[j] for j in O))
    def mass(O): return sum(w[j] for j in O)
    R = {i:cover(H[i]) for i in live}
    b = {i:2*mass(H[i])-mass(R[i]) for i in live}
    obstruction = Counter()
    for k in range(len(live)+1):
        for L in combinations(live,k):
            O = set(L)
            if 2*mass(O) <= mass(cover(O)): continue
            I = {i for i in live if b[i] <= 0}
            rounds = 0
            while not O&I:
                low = max([0]+[mass(O-R[i])-b[i] for i in I])
                J = I | {i for i in live if b[i]<=low and H[i]&I}
                if J==I:
                    print("STRICT PAIR REPAIR", F, w, s, O, I, low, b)
                    raise SystemExit
                I = J
                rounds += 1
            obstruction[rounds]+=1
    return dict(obstruction)

for n in (4,5,6):
    m = n-1
    # Incoming/outgoing/missing at d are fully labelled on each fixed exterior.
    exts = []
    for a in product(range(3),repeat=m):
        out = sum(1<<(j+1) for j,v in enumerate(a) if v==1)
        inc = tuple(int(v==2) for v in a)
        exts.append((out,inc))
    binary = sorted(product(range(2),repeat=n),key=lambda y:(sum(y),y))[1:]
    Y = np.array(binary,dtype=np.int16)
    assert np.all(Y.sum(axis=1)>0)
    stats = Counter()
    nontrivial = Counter()
    hardest = None
    reps = 0
    for A,mult in relabel_orbits(m):
        reps += 1
        A2 = [f<<1 for f in A]
        for out,inc in exts:
            F = [out]+[x+y for x,y in zip(A2,inc)]
            rows,c,h = matrices(F)
            if c==0:
                stats["empty clean set"]+=mult
                continue
            M = np.array(rows,dtype=np.int16)
            ok = np.flatnonzero((Y@M<=0).all(axis=1))
            if len(ok):
                y = binary[int(ok[0])]
                stats["binary support "+str(sum(y))]+=mult
                if any(y[1:]) and y[0]:
                    nontrivial[sum(y)]+=mult
                continue
            sol = linprog(np.ones(n),A_ub=M.T,b_ub=np.zeros(n),
                          A_eq=[np.ones(n)],b_eq=[1],bounds=(0,None),method="highs")
            if sol.success:
                y = integerize(sol.x)
                assert min(y)>=0 and max(y)>0
                assert all(sum(y[i]*rows[i][j] for i in range(n))<=0 for j in range(n))
                stats["nonbinary dual"]+=mult
                metric = (max(y),sum(y))
                if hardest is None or metric>hardest[0]: hardest=(metric,F,y)
            else:
                p = linprog(np.ones(n),A_ub=-M,b_ub=-np.ones(n),
                            bounds=(1,None),method="highs")
                assert p.success
                w = integerize(p.x)
                gaps = [sum(a*b for a,b in zip(row,w)) for row in rows]
                assert min(w)>0 and min(gaps)>0
                print("EXACT RELAXATION WITNESS",n,F,w,"modified gaps",gaps,
                      "clean",list(bit_indices(c)),"holes",list(bit_indices(h)))
                print("profitable outgoing sets blocked at each closure depth per head",
                      [(s,test_outgoing(F,w,s)) for s in bit_indices(c)])
                raise SystemExit
    assert sum(stats.values())==3**(n*(n-1)//2)
    print("order",n,"exterior representatives",reps,"labelled rooted census",dict(stats),
          "chosen binary dual uses root and exterior",dict(nontrivial),
          "largest verified fractional-dual numerators example",hardest,flush=True)
```
