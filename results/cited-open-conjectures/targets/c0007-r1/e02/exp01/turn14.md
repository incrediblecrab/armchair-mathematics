```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
from random import Random
from time import monotonic
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = monotonic()
rng = Random(42214)
seed = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800",16)
path = ((0,5),(1,5),(1,4),(2,4),(2,3))

def clique_partition(n,mask):
    B = [0]*n
    for t,(i,j) in enumerate(combinations(range(n),2)):
        if not (mask>>t&1):
            B[i] |= 1<<j
            B[j] |= 1<<i
    cl = []
    for k in range(min(5,n),0,-1):
        for A in combinations(range(n),k):
            if all(B[i]>>j&1 for i,j in combinations(A,2)):
                cl.append(sum(1<<i for i in A))
    at = [[s for s in cl if s>>i&1] for i in range(n)]
    @lru_cache(None)
    def cover(S,k):
        if not S: return ()
        if S.bit_count()>5*k or not k: return None
        cand = min(([s for s in at[i] if s&S==s and (S^s).bit_count()<=5*(k-1)]
                    for i in range(n) if S>>i&1),key=len)
        for s in cand:
            rest = cover(S^s,k-1)
            if rest is not None: return (s,)+rest
        return None
    for k in range((n+4)//5,n+1):
        part = cover((1<<n)-1,k)
        if part is not None:
            return sorted(([i for i in range(n) if s>>i&1] for s in part),
                          key=lambda g:(-len(g),g[0]))

seedpart = clique_partition(25,seed)
print("minimum partition of seed into blue cliques of size <=5:",
      [[v+1 for v in A] for A in seedpart],flush=True)

def direct(n,m):
    red = {p for t,p in enumerate(combinations(range(n),2)) if m>>t&1}
    K = sum(all(p in red for p in combinations(A,2)) for A in combinations(range(n),5))
    P = sum(all((A[i],A[j]) not in red for i,j in path) for A in combinations(range(n),6))
    print("DIRECT",n,hex(m),"red K5",K,"/",comb(n,5),"blue AP6",P,"/",comb(n,6),flush=True)
    assert K==P==0

def attempt(sizes,orders,deadline):
    # The vertex order is itself a SAT variable. Vertices of each
    # prescribed blue clique have fixed internal order but arbitrary
    # interleaving with all other cliques. Cross colors are unrestricted.
    n = sum(sizes)
    V = list(range(n))
    pairs = list(combinations(V,2))
    E = {p:i for i,p in enumerate(pairs,1)}
    O = {p:len(E)+i for i,p in enumerate(pairs,1)}
    groups = []
    g = []
    for k,b in enumerate(sizes):
        groups.append(list(range(len(g),len(g)+b)))
        g.extend([k]*b)
    def lt(i,j):
        return O[i,j] if i<j else -O[j,i]
    def edge(i,j):
        return E[min(i,j),max(i,j)]
    C = []
    for i,j in pairs:
        if g[i]==g[j]: C.extend(([E[i,j]],[O[i,j]]))
    for k in range(len(groups)):
        for l in range(k+1,len(groups)):
            if sizes[k]==sizes[l]:
                C.append([lt(groups[k][0],groups[l][0])])
    for a,b,c in combinations(V,3):
        x,y,z = O[a,b],O[b,c],O[a,c]
        C.extend(([-x,-y,z],[x,y,-z]))
    for A in combinations(V,5):
        if len({g[i] for i in A})==5:
            C.append([E[p] for p in combinations(A,2)])
    top = 2*len(E)
    def card(xs,k,lower):
        nonlocal top
        enc = (CardEnc.atleast if lower else CardEnc.atmost)(
            xs,bound=k,top_id=top,encoding=EncType.seqcounter)
        top = max(top,enc.nv)
        C.extend(enc.clauses)
    cross = [v for (i,j),v in E.items() if g[i]!=g[j]]
    card(cross,4*n-10-sum(comb(b,2) for b in sizes),False)
    for i in V:
        card([edge(i,j) for j in V if g[j]!=g[i]],n-19-(sizes[g[i]]-1),True)
    def forbid(A):
        z = [-lt(i,j) for i,j in zip(A,A[1:]) if g[i]!=g[j]]
        z.extend(-edge(A[i],A[j]) for i,j in path if g[A[i]]!=g[A[j]])
        return tuple(sorted(z))
    # Every AP6 confined to two parts can be forbidden before search:
    # choose its vertices and shuffle the two internally ordered lists.
    local = set()
    for G,H in combinations(groups,2):
        for k in range(1,6):
            for X in combinations(G,k):
                for Y in combinations(H,6-k):
                    for loc in combinations(range(6),k):
                        xx,yy = iter(X),iter(Y)
                        local.add(forbid(tuple(next(xx) if t in loc else next(yy) for t in range(6))))
    C.extend(local)
    A = np.array(list(combinations(V,6)),dtype=np.int16)
    stats = Counter()
    print("family",sizes,"two-clique cuts",len(local),"initial clauses",len(C),flush=True)
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.set_phases([-v for v in cross]+list(O.values()))
        def search(fixed,until):
            while monotonic()<until:
                s.conf_budget(9000)
                ans = s.solve_limited(assumptions=fixed)
                if ans is None: continue
                if ans is False: return "UNSAT",None
                pos = set(s.get_model())
                order = sorted(V,key=lambda i:sum(lt(j,i) in pos for j in V if i!=j))
                B = np.zeros((n,n),dtype=bool)
                for (i,j),v in E.items():
                    B[i,j]=B[j,i]=v in pos
                X = np.asarray(order,dtype=np.int16)[A]
                good = np.ones(len(A),dtype=bool)
                for i,j in path: good &= B[X[:,i],X[:,j]]
                if not good.any():
                    m = sum(1<<t for t,(i,j) in enumerate(pairs) if not B[order[i],order[j]])
                    direct(n,m)
                    return "SAT",m
                cuts = {forbid(Z) for Z in X[good].tolist()}
                s.append_formula(cuts)
                stats["separation rounds"]+=1
                stats["path cuts"]+=len(cuts)
            return "budget",None
        # First visit fixed words, some derived from the almost-model.
        # Canonicalize first occurrences among interchangeable equal-sized parts.
        for word in orders:
            if monotonic()>deadline-15: break
            perm = {}
            for size in set(sizes):
                ids = [i for i,b in enumerate(sizes) if b==size]
                for a,b in zip(sorted(ids,key=word.index),ids): perm[a]=b
            used = [iter(G) for G in groups]
            order = [next(used[perm[id]]) for id in word]
            status,m = search([lt(i,j) for i,j in zip(order,order[1:])],
                              min(deadline,monotonic()+1.4))
            stats["fixed word "+status]+=1
            if m is not None: return m
        # Exhaustive family at the encoding level; no layout restrictions.
        status,m = search([],deadline)
        print("all interleavings",status,"(UNSAT, if returned, is family-only and unreplayed)",
              dict(stats),"conflicts",s.accum_stats()["conflicts"],flush=True)
        return m

def words(sizes,initial):
    base = [i for i,b in enumerate(sizes) for _ in range(b)]
    good = [initial] if initial else []
    good += [base,sorted(base,key=lambda i:0)]
    good.append([i for k in range(max(sizes)) for i,b in enumerate(sizes) if k<b])
    for w in good: yield w[:]
    for _ in range(110):
        w = rng.choice(good)[:]
        if rng.random()<.25: rng.shuffle(w)
        else:
            for j in range(rng.randrange(1,15)):
                a = rng.randrange(len(w))
                w.insert(rng.randrange(len(w)),w.pop(a))
        yield w

sizes0 = tuple(map(len,seedpart))
word0 = [next(j for j,G in enumerate(seedpart) if i in G) for i in range(25)]
jobs = [(sizes0,word0,85)]
if sizes0!=(5,5,5,5,5): jobs.append(((5,5,5,5,5),None,80))
if sizes0!=(5,5,5,5,4,1): jobs.append(((5,5,5,5,4,1),None,60))
m = None
for sizes,w,secs in jobs:
    if monotonic()>start+245: break
    m = attempt(sizes,words(sizes,w),min(start+251,monotonic()+secs))
    if m is not None: break
if m is not None:
    part = clique_partition(25,m)
    sizes = tuple(map(len,part))+(1,)
    oldword = [next(j for j,G in enumerate(part) if i in G) for i in range(25)]
    insertions = [oldword[:p]+[len(part)]+oldword[p:] for p in range(26)]
    attempt(sizes,insertions,start+283)
```
