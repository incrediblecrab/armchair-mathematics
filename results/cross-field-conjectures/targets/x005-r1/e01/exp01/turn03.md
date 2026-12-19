```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

V = "s a1 a2 p a3 a4 x a5 c1 y b4 z b5 c2 b3 b2 b1 T".split()
B = {v:1<<i for i,v in enumerate(V)}
post = V[V.index("x")+1:]
G0 = dict(zip(V, map(tuple, [
    ["a1","a2"], ["a3"], ["p","a4"], ["a3"], ["x"], ["x"],
    ["a5","b4"], ["c1"], ["y","b4"], ["b3"], ["z"], ["b5","b1","b2"],
    ["c2"], ["b3","b2"], ["b1"], ["T"], ["T"], []
])))
P = ["s a1 a3 x","s a2 p a3 x","s a2 a4 x"]
R = ["x a5 c1","x b4 z b5 c2"]
mask = lambda names: sum(B[v] for v in set(names.split()))
PM = [mask(p) for p in P]
RM = [mask(r) for r in R]
protect = {e for r in R for e in zip(r.split(),r.split()[1:])}
A = ("c1","c2")
policies = list(product(range(2),repeat=2))
fixed = [0,1,3]  # 00, 01, 11
pairs = list(combinations(range(3),2))

def graphs(extra):
    g = G0.copy()
    g["y"] += extra
    yield None,g
    for u in post:
        if u in A: continue
        back = {u}
        for v in reversed(V):
            if any(w in back for w in g[v]): back.add(v)
        for old in g[u]:
            if (u,old) in protect: continue
            for w in post:
                if w==old or w in back: continue
                h = g.copy()
                h[u] = tuple(dict.fromkeys(w if t==old else t for t in g[u]))
                yield (u,old,w),h

# Direct enumeration of the literal identity-plus-guard labeling idea:
# prefix i sees exactly its identity, first placed at a1, p, a4 respectively.
# The guard occurs only after x. Suffix mates are optional.
cs = []
for mates in product([0]+[B[v] for v in post],repeat=3):
    nonzero = [t for t in mates if t]
    if len(nonzero)!=len(set(nonzero)): continue
    ids = tuple(B[v]|m for v,m in zip(("a1","p","a4"),mates))
    spare = [B[v] for v in post if B[v] not in nonzero]
    for k in (1,2):
        cs.extend(ids+(sum(t),) for t in combinations(spare,k))
C = np.array(cs,dtype=np.int32)
del cs

def strict_test(G):
    @lru_cache(None)
    def full(h):
        return np.all((C & h)!=0,axis=1)
    @lru_cache(None)
    def eve(v,h,pol):
        h |= B[v]
        if v=="T": return full(h)
        if v in A and pol>=0:
            return eve(G[v][policies[pol][A.index(v)]],h,pol)
        children = [eve(w,h,pol) for w in G[v]]
        return (np.logical_and if v in A else np.logical_or).reduce(children)
    wins = ~np.logical_or.reduce([eve("x",m,fixed[i]) for i,m in enumerate(PM)])
    forced = {(i,j):eve(G[u][1-policies[fixed[i]][j]],m|RM[j],-1)
              for i,m in enumerate(PM) for j,u in enumerate(A)}
    pat = np.zeros(len(C),dtype=np.int8)
    for k,(i,h) in enumerate(pairs):
        pat |= np.logical_or.reduce([forced[i,j]&forced[h,j] for j in range(2)
                if policies[fixed[i]][j]!=policies[fixed[h]][j]]).astype(np.int8)<<(2-k)
    count = np.bincount(pat[wins],minlength=8)
    best = max(np.flatnonzero(count),key=lambda n:int(n).bit_count())
    label = C[np.flatnonzero(wins & (pat==best))[0]]
    witness = [[v for v in V if B[v]&f] for f in label]
    full.cache_clear()
    eve.cache_clear()
    return tuple(map(int,count)),format(best,"03b"),witness

strict_tot = Counter()
strict_best = (-1,)
for edit,G in graphs(()):
    cnt,pat,wit = strict_test(G)
    strict_tot.update({format(i,"03b"):n for i,n in enumerate(cnt)})
    if edit is None:
        print("STRICT base:",len(C),"labelings;",cnt,"by mask 000..111; witness",pat,wit,flush=True)
    if pat.count("1")>strict_best[0]:
        strict_best = (pat.count("1"),edit,pat,wit)
print("STRICT across 26 graphs (graph,labeling counts):",dict(strict_tot),"best:",strict_best,flush=True)

# The supplied text extraction omits the drawn arrows out of y, except that
# the proof explicitly uses y->b3. Check that the static-policy conclusion
# does not depend on omitting other possible direct exits to b1, b2, or T.
# This is a robustness check on the interpretation of the same Figure 2.
def signature(G):
    @lru_cache(None)
    def paths(v,a):
        if v=="T": return (B[v],)
        succ = [G[v][a[A.index(v)]]] if v in A else G[v]
        hs = {B[v]|m for w in succ for m in paths(w,a)}
        return tuple(sorted(h for h in hs if not any(h!=m and (h|m)==m for m in hs)))
    return tuple(paths("x",a) for a in policies)

@lru_cache(None)
def static_obstruction(sig):
    pool = IDPool()
    f = []
    X = {(v,c):pool.id() for v in V for c in range(4)}
    for v in V:
        f.extend([-X[v,c],-X[v,d]] for c,d in combinations(range(4),2))
    for c in range(4):
        xs = [X[v,c] for v in V]
        f.append(xs)
        f.extend(CardEnc.atmost(xs,2,vpool=pool,encoding=EncType.seqcounter).clauses)
        if c:
            for j,v in enumerate(V):
                f.append([-X[v,c]]+[X[t,c-1] for t in V[:j]])
    @lru_cache(None)
    def OR(xs):
        if len(xs)==1: return xs[0]
        b = pool.id()
        f.append([-b,*xs])
        f.extend([b,-x] for x in xs)
        return b
    def AND(xs): return -OR(tuple(sorted({-x for x in xs})))
    @lru_cache(None)
    def complete(h):
        return AND(OR(tuple(X[v,c] for v in V if h&B[v])) for c in range(4))
    safe = {(i,a):AND(-complete(m|t) for t in sig[a]) for i,m in enumerate(PM) for a in range(4)}
    for i,a in enumerate(fixed): f.append([safe[i,a]])
    for i,j in pairs:
        for a in range(4): f.append([-safe[i,a],-safe[j,a]])
    with Solver(name="g4",bootstrap_with=f) as solver:
        if not solver.solve(): return None
        pos = set(solver.get_model())
        return tuple(tuple(v for v in V if X[v,c] in pos) for c in range(4))

for size in range(4):
    for extra in combinations(("b1","b2","T"),size):
        n = failures = 0
        for edit,G in graphs(extra):
            n += 1
            witness = static_obstruction(signature(G))
            if witness is not None:
                failures += 1
                if failures==1: print("non-shared static policies:",extra,edit,witness,flush=True)
        print("extra exits",extra,"graphs",n,"graphs allowing disjoint safe policy sets",failures,flush=True)
print("distinct static checks:",static_obstruction.cache_info().currsize)
```
