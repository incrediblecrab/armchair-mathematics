```python
from functools import cache
from itertools import combinations
from collections import Counter
from fractions import Fraction
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

n = 10
chords = [e for e in combinations(range(n),2) if 1 < e[1]-e[0] < 9]
bit = {e:1<<i for i,e in enumerate(chords)}
def edge(i,j):
    return bit.get(tuple(sorted((i,j))),0)

@cache
def tri(a,b):
    if b-a<=1:
        return (0,)
    return tuple(x|y|edge(a,k)|edge(k,b) for k in range(a+1,b)
                 for x in tri(a,k) for y in tri(k,b))

T = sorted(tri(0,9))
F = [sum(edge(i,j) for j in range(10)) for i in range(10)]
N = sorted(set(T)-set(F))
assert len(T)==len(set(T))==1430 and len(N)==1420
def surviving(I):
    return [t for t in N if all(t&F[i] for i in I)]

need_lp = []
for k in range(2,6):
    I = (0,k)
    S = surviving(I)
    # First try matching the complement of a largest chord star into the star.
    e = max(bit.values(), key=lambda b:sum(bool(t&b) for t in S))
    L = [t for t in S if not t&e]
    R = [t for t in S if t&e]
    A = csr_matrix([[not a&b for b in R] for a in L],dtype=np.int8)
    match = maximum_bipartite_matching(A,perm_type="column")
    pairs = [(L[i],R[j]) for i,j in enumerate(match) if j>=0]
    # Extend the matching on its unused vertices, if helpful.
    used = {u for p in pairs for u in p}
    for a in S:
        if a not in used:
            b = next((b for b in S if b not in used and not a&b),None)
            if b is not None:
                pairs.append((a,b))
                used.update((a,b))
    assert len(used)==2*len(pairs) and all(not a&b for a,b in pairs)
    bound = 2+len(S)-len(pairs)
    print("PAIR",I,"nonfans",len(S),"star chord",chords[e.bit_length()-1],
          "star size",len(R),"cross-matched",sum(match>=0),
          "total matching",len(pairs),"bound including fans",bound,flush=True)
    if bound>429:
        need_lp.append(I)

group = [(s,b) for s in (-1,1) for b in range(10)]
@cache
def image(t,s,b):
    return sum(edge((s*i+b)%10,(s*j+b)%10) for i,j in chords if t&bit[i,j])

def master(I):
    start = monotonic()
    S = surviving(I)
    G = [(s,b) for s,b in group if {(s*i+b)%10 for i in I}==set(I)]
    index = {t:i for i,t in enumerate(S)}
    orb = [-1]*len(S)
    reps, sizes = [], []
    for i,t in enumerate(S):
        if orb[i]<0:
            O = {image(t,s,b) for s,b in G}
            for u in O:
                orb[index[u]] = len(reps)
            reps.append(i)
            sizes.append(len(O))
    r = len(reps)
    B = [1<<i for i in range(len(S))]
    adj = [sum(b for u,b in zip(S,B) if not t&u) for t in S]
    witness = {}
    def extend(q,p,types):
        witness.setdefault(tuple(sorted(types)),p)
        while q:
            b = q&-q
            q ^= b
            i = b.bit_length()-1
            extend(q&adj[i],p+(i,),types+(orb[i],))
    for k,i in enumerate(reps):
        tail = sum(b for j,b in enumerate(B) if orb[j]>=k)
        extend(adj[i]&tail,(i,),(k,))
    cols = list(witness)
    nc = len(cols)
    lens = np.fromiter(map(len,cols),dtype=np.int32,count=nc)
    ind = np.fromiter((i for c in cols for i in c),dtype=np.int32,count=int(lens.sum()))
    ptr = np.r_[0,np.cumsum(lens,dtype=np.int32)]
    A = csc_matrix((np.ones(len(ind),dtype=np.int32),ind,ptr),shape=(r,nc))
    A.sum_duplicates()
    print("MASTER",I,"vertices",len(S),"rows",r,"all column counts",
          sorted(Counter(map(len,cols)).items()),"enumeration seconds",
          round(monotonic()-start,2),flush=True)

    rng = np.random.default_rng(8149)
    active = lens==1
    active[rng.choice(nc,min(nc,4000),replace=False)] = True
    bvec = np.array(sizes,dtype=np.int64)
    for it in range(120):
        J = np.flatnonzero(active)
        sub = A[:,J]
        sol = linprog(np.ones(len(J)),A_ub=-sub,b_ub=-bvec,
                      method="highs-ds",bounds=(0,None))
        assert sol.success, sol.message
        prices = -sol.ineqlin.marginals
        score = A.T@prices
        violated = np.flatnonzero((score>1+1e-8)&~active)
        if not len(violated):
            break
        if len(violated)>1200:
            k = 900
            high = violated[np.argpartition(-score[violated],k)[:k]]
            random = rng.choice(violated,300,replace=False)
            violated = np.union1d(high,random)
        active[violated] = True
    else:
        raise RuntimeError("Pricing did not finish")
    # Integer cover of orbit multiplicities. Singleton corrections also make
    # every bound rigorous if the LP basis has large rational denominators.
    best = None
    for d in (1,2,3,4,5,6,10,12,20,30,60,120,600,10000,1000000):
        w = np.rint(sol.x*d).astype(np.int64)
        deficit = np.maximum(0,d*bvec-sub@w)
        cost = Fraction(int(w.sum()+deficit.sum()),d)
        if best is None or cost<best[0]:
            best = (cost,d,w,deficit)
    cost,d,w,deficit = best
    assert np.all(sub@w+deficit>=d*bvec)
    # Independent exact dual lower bound, priced against *every* column.
    low = Fraction(0)
    for h in (1,2,3,4,5,6,10,12,20,30,60,120,600,10000,1000000):
        z = np.maximum(0,np.rint(prices*h).astype(np.int64))
        peak = int((A.T@z).max())
        if peak:
            value = Fraction(int(bvec@z),peak)
            if value>low:
                low, dual, dualden = value,z,peak
    print("RESULT",I,"exact cover-cost interval",str(low),str(cost),
          "integer family bound including fans",cost.numerator//cost.denominator+len(I),
          "rounds",it+1,"active columns",len(J),"positive weights",int((w>0).sum()),
          "d",d,"singleton correction mass",int(deficit.sum()),"seconds",
          round(monotonic()-start,2),flush=True)
    print("DUAL",I,"denom",dualden,"price histogram",sorted(Counter(map(int,dual)).items()),
          flush=True)

for I in [(),(0,)]+need_lp:
    master(I)
```
