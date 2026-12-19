```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
import numpy as np
from scipy.optimize import linprog

# Test r=9 with an automorphism rotating the five classes, without assuming
# any permutation symmetry within a class. Label vertices (c,i); rotation
# is (c,i)->(c+1,i). A local test uses three labels, not a path alignment:
# all four class orders and all assignments of labels to paths are free.
labels = range(3)
classes = range(5)
pairs = list(combinations(labels, 2))
N = 1 << 18
U = (1 << N) - 1
masks = np.arange(N, dtype=np.uint32)
def pack(x):
    return int.from_bytes(np.packbits(x, bitorder="little").tobytes(), "little")
bits = [pack((masks >> k) & 1) for k in range(18)]
def literal(c, i, d, j):
    s = (d-c) % 5
    assert s != 0
    if i == j:
        return 2*i + min(s,5-s)-1, s <= 2
    if i < j:
        return 6 + 4*pairs.index((i,j)) + s-1, True
    k, sign = literal(d,j,c,i)
    return k, not sign
arc = {}
for c,d in permutations(classes, 2):
    for i,j in product(labels,repeat=2):
        k,sign = literal(c,i,d,j)
        arc[(c,i),(d,j)] = bits[k] if sign else U ^ bits[k]

# For each pivot pair and nonpivot tuple, one bit per local host indicates
# whether at least one ordered path is completed by both pivots.
avail = {pair:{} for pair in pairs}
tuples = list(product(labels,repeat=4))
orders = list(permutations(range(4)))
for t in tuples:
    vs = [(c+1,t[c]) for c in range(4)]
    for pair in pairs:
        m = 0
        x,y = [(0,i) for i in pair]
        for a,b,c,d in orders:
            A,B,C,D = vs[a],vs[b],vs[c],vs[d]
            m |= (arc[x,A] & arc[y,A] & arc[A,B] & arc[B,C] & arc[C,D]
                  & arc[D,x] & arc[D,y])
        avail[pair][t] = m

good = 0
for cols in product(list(permutations(labels)),repeat=4):
    a,b,c = zip(*cols)
    good |= avail[0,1][a] & avail[1,2][b] & avail[0,2][c]
bad = np.flatnonzero(np.unpackbits(
    np.frombuffer((U ^ good).to_bytes(N//8,"little"),dtype=np.uint8),
    bitorder="little")).astype(np.uint32)
print("All three-label class-rotating hosts:",N,"with splice:",good.bit_count(),
      "without:",len(bad),flush=True)

# Independent direct witness search, including host reconstruction.
def direct(mask):
    def ok(a,b):
        k,s = literal(*a,*b)
        return bool(mask >> k & 1) == s
    paths = {}
    for pair in pairs:
        for t in tuples:
            vs = [(c+1,t[c]) for c in range(4)]
            for p in permutations(vs):
                if (all(ok((0,i),p[0]) and ok(p[-1],(0,i)) for i in pair) and
                    all(ok(u,v) for u,v in zip(p,p[1:]))):
                    paths[pair,t] = p
                    break
    for cols in product(list(permutations(labels)),repeat=4):
        a,b,c = zip(*cols)
        ps = [paths.get(key) for key in [((0,1),a),((1,2),b),((0,2),c)]]
        if all(ps):
            cyc = [v for i,p in enumerate(ps) for v in ((0,i),*p)]
            assert len(set(cyc)) == 15
            assert Counter(c for c,i in cyc) == dict.fromkeys(classes,3)
            assert all(ok(u,v) for u,v in zip(cyc,cyc[1:]+cyc[:1]))
            return cyc
for z in [0,0x215ab,0x3111,0x3ffff,(good & -good).bit_length()-1,
          *([int(bad[len(bad)//2])] if len(bad) else [])]:
    assert bool(direct(z)) == bool(good >> z & 1)
print("Direct path and cycle checks passed.",flush=True)

# Each pair of distinct labels has four cross-class displacements. Write
# w_ij for the number directed from i to j. Balanced host degrees imply
# w_ji=4-w_ij and sum_{j!=i} w_ij=2(r-1), since i has two own-label arcs.
pop4 = np.array([i.bit_count() for i in range(16)],dtype=np.int16)
W = np.zeros((len(bad),3,3),dtype=np.int16)
for k,(i,j) in enumerate(pairs):
    w = pop4[(bad >> (6+4*k)) & 15]
    W[:,i,j],W[:,j,i] = w,4-w
star = sum((W[:,i,(i+1)%3]-2)*(W[:,i,(i+2)%3]-2) for i in labels)
print("Bad local hosts by sum of centered two-edge star products:",
      sorted(Counter(map(int,star)).items()),flush=True)
reg = np.all(W.sum(axis=2)==4,axis=1)
print("Bad local hosts regular on their 15 vertices:",int(reg.sum()),flush=True)

# Can bad triples cover a globally regular r-label host? Seek a score on
# the pair of weights incident with one sampled label. A rational certificate
# separates bad triple scores from the exact sampling-without-replacement
# mean. Check r=9 first; then compute the scope of any certificate.
def sig(a,b):
    return min(tuple(sorted((a,b))),tuple(sorted((4-a,4-b))))
types = sorted({sig(a,b) for a,b in product(range(5),repeat=2)})
lookup = np.array([[types.index(sig(a,b)) for b in range(5)] for a in range(5)])
S = np.stack([lookup[W[:,i,(i+1)%3], W[:,i,(i+2)%3]] for i in labels],axis=1)
B = sorted({tuple(list(row).count(i) for i in range(len(types)))
            for row in np.unique(np.sort(S,axis=1),axis=0)})
def distribution(ns):
    v = [0]*len(types)
    for a,b in combinations_with_replacement(range(5),2):
        v[lookup[a,b]] += ns[a]*ns[b] if a!=b else ns[a]*(ns[a]-1)//2
    return tuple(v)
def profiles(r):
    n = r-1
    for a,b,d in product(range(n+1),repeat=3):
        s = 2*a+b-d
        if s<0 or s%2:
            continue
        e = s//2
        c = n-a-b-d-e
        if c>=0:
            yield distribution((a,b,c,d,e))
def exact_fit(r):
    P = sorted(set(profiles(r)))
    den = (r-1)*(r-2)//2
    assert all(sum(v)==den for v in P)
    A = [list(v)+[0] for v in B]+[[-x/den for x in v]+[1] for v in P]
    res = linprog([0]*len(types)+[-1],A_ub=A,b_ub=np.zeros(len(A)),
                  bounds=[(-1,1)]*len(types)+[(None,None)],method="highs")
    assert res.success
    q = [F(float(x)).limit_denominator(10**6) for x in res.x[:-1]]
    score = lambda v:sum(a*b for a,b in zip(q,v))
    lo,hi = 3*min(map(score,P))/den,max(map(score,B))
    return q,lo,hi
q,lo,hi = exact_fit(9)
print("r=9 exact regular mean lower bound:",lo,"bad maximum:",hi,
      "score:",[(s,str(x)) for s,x in zip(types,q)],flush=True)
if lo > hi:
    print("Every regular r=9 host with a class-rotating order-five automorphism has a splice.")
else:
    # Decide weight-level feasibility at r=9 directly. Forbid a weight
    # triple only when ALL local orientations with those weights splice.
    from pysat.solvers import Minicard
    from pysat.card import CardEnc,EncType
    from pysat.formula import IDPool
    allowed = {tuple(map(int,v)) for v in np.unique(
        np.stack([W[:,i,j] for i,j in pairs],axis=1),axis=0)}
    forbidden = sorted(set(product(range(5),repeat=3))-allowed)
    print("Allowed/forbidden ordered weight triples:",len(allowed),len(forbidden),flush=True)
    r = 9
    pool = IDPool()
    ed = list(combinations(range(r),2))
    E = {(i,j,w):pool.id(("w",i,j,w)) for i,j in ed for w in range(5)}
    D = {(i,j,s):pool.id(("d",i,j,s)) for i,j in ed for s in range(1,5)}
    with Minicard() as solver:
        for i,j in ed:
            xs = [E[i,j,w] for w in range(5)]
            solver.add_clause(xs)
            solver.add_atmost(xs,1)
            for w in range(5):
                for s in range(1,5):
                    solver.add_clause([-E[i,j,w],D[i,j,s] if w>=s else -D[i,j,s]])
        for i in range(r):
            xs = [(D[i,j,s] if i<j else -D[j,i,s])
                  for j in range(r) if i!=j for s in range(1,5)]
            solver.add_atmost(xs,16)
            solver.add_atmost([-x for x in xs],16)
        for i,j,k in combinations(range(r),3):
            for a,b,c in forbidden:
                solver.add_clause([-E[i,j,a],-E[i,k,b],-E[j,k,c]])
        # Relabel to sort the weights out of the first label.
        for j in range(1,r-1):
            for s in range(1,5):
                solver.add_clause([-D[0,j,s],D[0,j+1,s]])
        solver.conf_budget(30000)
        result = solver.solve_limited()
        print("Weight relaxation SAT status:",result)
        if result is True:
            pos = {k for k in solver.get_model() if k>0}
            wt = {ij:next(w for w in range(5) if E[*ij,w] in pos) for ij in ed}
            assert all(sum(wt[i,j] if i<j else 4-wt[j,i] for j in range(r) if i!=j)==16
                       for i in range(r))
            assert all((wt[i,j],wt[i,k],wt[j,k]) in allowed for i,j,k in combinations(range(r),3))
            print("Weight relaxation witness (not an orientation):",list(wt.values()))
```
