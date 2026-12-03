```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
from random import Random
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
rng = Random(42217)
seed = int("999d74e81fbbf3f7e15df57fdefdfbfed67dbdff6bf8a777efbfffb15efa54efdf78fffc40",16)
path = ((0,5),(1,5),(1,4),(2,4),(2,3))

def graph(n,m):
    b = np.zeros((n,n),dtype=bool)
    for t,(i,j) in enumerate(combinations(range(n),2)):
        b[i,j] = b[j,i] = not (m>>t&1)
    return b

@lru_cache(None)
def subsets(n,k):
    return np.array(list(combinations(range(n),k)),dtype=np.int16)

def paths(B):
    A = subsets(len(B),6)
    return A[np.logical_and.reduce([B[A[:,i],A[:,j]] for i,j in path])]

def direct(B):
    n = len(B)
    pairs = list(combinations(range(n),2))
    red = {p for p in pairs if not B[p]}
    K = sum(all(p in red for p in combinations(A,2)) for A in combinations(range(n),5))
    P = [A for A in combinations(range(n),6) if all((A[i],A[j]) not in red for i,j in path)]
    mask = sum(1<<t for t,p in enumerate(pairs) if p in red)
    print("DIRECT",n,hex(mask),"red K5",K,"/",comb(n,5),"blue AP6",len(P),"/",comb(n,6),
          "sorted APs (1-based)",[tuple(x+1 for x in A) for A in P[:8]],
          "blue edges",len(pairs)-len(red),flush=True)
    return K,P

@lru_cache(None)
def one_tables(h):
    A = subsets(h,5)
    tab = []
    for r in range(6):
        ix = lambda a:a-(a>r)
        old = [A[:,ix(a)]*h+A[:,ix(b)] for a,b in path if r not in (a,b)]
        nbr = sorted(ix(b if a==r else a) for a,b in path if r in (a,b))
        xy = A[:,nbr[0]]*h+A[:,nbr[-1]]
        lo = A[:,r-1]+1 if r else np.zeros(len(A),dtype=int)
        hi = A[:,r] if r<5 else np.full(len(A),h)
        gaps = (np.uint32(1)<<(hi+1).astype(np.uint32))-(np.uint32(1)<<lo.astype(np.uint32))
        tab.append((old,xy,gaps))
    return tab

def solve_core(G,deleted,seconds):
    # All deleted vertices are completely uncolored and may be reinserted
    # ANYWHERE. Only their mutual labeling order is fixed, without loss.
    n = len(G)
    old = [v for v in range(n) if v not in deleted]
    orig = old+sorted(deleted)
    h = len(old)
    core = G[np.ix_(old,old)]
    assert not len(paths(core))
    B0 = G[np.ix_(orig,orig)]
    fresh = list(range(h,n))
    E = {(a,b):i for i,(a,b) in enumerate(
        ((a,b) for a,b in combinations(range(n),2) if b>=h),1)}
    top = len(E)
    C = []
    before = {}
    # before[x,i] means that new vertex x precedes old vertex i.
    for x in fresh:
        for i in range(h):
            top+=1
            before[x,i]=top
            if i: C.append([-before[x,i-1],top])
            if x>h: C.append([-top,before[x-1,i]])
    for k in range(min(5,len(fresh))+1):
        for A in combinations(range(h),5-k):
            if any(core[i,j] for i,j in combinations(A,2)): continue
            for X in combinations(fresh,k):
                C.append([E[a,b] for a,b in combinations(A+X,2) if b>=h])

    F = np.zeros(h*h,dtype=np.uint32)
    for oldidx,xy,gaps in one_tables(h):
        yes = np.logical_and.reduce([core.ravel()[z] for z in oldidx])
        np.bitwise_or.at(F,xy[yes],gaps[yes])
    for xy in np.flatnonzero(F):
        i,j = divmod(int(xy),h)
        gapmask = int(F[xy])
        lo = 0
        while lo<=h:
            if not (gapmask>>lo&1):
                lo+=1
                continue
            hi = lo
            while hi<h and gapmask>>(hi+1)&1: hi+=1
            for x in fresh:
                cl = [-E[i,x]]
                if i!=j: cl.append(-E[j,x])
                if lo: cl.append(before[x,lo-1])
                if hi<h: cl.append(-before[x,hi])
                C.append(cl)
            lo=hi+1

    def card(xs,k,lower):
        nonlocal top
        if lower and k<=0 or not lower and k>=len(xs): return
        if lower and k>len(xs) or not lower and k<0:
            C.append([])
            return
        enc = (CardEnc.atleast if lower else CardEnc.atmost)(
            xs,bound=k,top_id=top,encoding=EncType.seqcounter)
        top = max(top,enc.nv)
        C.extend(enc.clauses)
    ecore = int(core.sum())//2
    card(list(E.values()),4*n-10-ecore,False)
    for x in fresh:
        card([E[i,x] for i in range(h)],4*(h+1)-10-ecore,False)
    for i in range(n):
        inc = [v for p,v in E.items() if i in p]
        card(inc,n-19-(int(core[i].sum()) if i<h else 0),True)

    phases = [v if B0[p] else -v for p,v in E.items()]
    phases.extend(v if orig[x]<orig[i] else -v for (x,i),v in before.items())
    deadline = monotonic()+seconds
    cuts = rounds = 0
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.set_phases(phases)
        while monotonic()<deadline:
            s.conf_budget(3000)
            ans = s.solve_limited()
            if ans is None: continue
            if ans is False: return "conditional UNSAT",rounds,cuts,None
            rounds+=1
            pos = set(s.get_model())
            gap = {x:sum(before[x,i] not in pos for i in range(h)) for x in fresh}
            order = sorted(range(n),key=lambda i:(i,1,0) if i<h else (gap[i],0,i))
            B = B0.copy()
            for (a,b),v in E.items():
                B[a,b]=B[b,a]=v in pos
            Z = B[np.ix_(order,order)]
            bad = paths(Z)
            if not len(bad): return "SAT",rounds,cuts,Z
            for P in bad:
                T = tuple(order[i] for i in P)
                assert sum(x>=h for x in T)>=2
                cl = []
                for i,j in path:
                    a,b = sorted((T[i],T[j]))
                    if b>=h: cl.append(-E[a,b])
                for a,b in zip(T,T[1:]):
                    if a<h<=b: cl.append(before[b,a])
                    if b<h<=a: cl.append(-before[a,b])
                s.add_clause(cl)
            cuts+=len(bad)
    return "budget",rounds,cuts,None

G = graph(25,seed)
K,P = direct(G)
assert K==0 and len(P)==2
sets = list(map(set,P))
covers = {d:[A for A in combinations(range(25),d) if all(s.intersection(A) for s in sets)]
          for d in (1,2,3)}
print("AP-hitting deletion sets by size",{d:len(z) for d,z in covers.items()},flush=True)
jobs = []
for d in (1,2):
    rng.shuffle(covers[d])
    jobs.extend((A,.55) for A in covers[d])
rng.shuffle(covers[3])
jobs.extend((A,1.1) for A in covers[3][:34])
seen = {A for A,_ in jobs}
for _ in range(1500):
    d = rng.choice((3,4,4,5,5,6,7,8,9))
    A = tuple(sorted(rng.sample(range(25),d)))
    if A not in seen and all(s.intersection(A) for s in sets):
        jobs.append((A,2.1 if d<=5 else 3.2))
        seen.add(A)

stats = Counter()
model = None
for A,sec in jobs:
    if monotonic()>start+246: break
    ans,r,c,model = solve_core(G,A,sec)
    stats[len(A),ans]+=1
    stats["separation rounds"]+=r
    stats["multi-new path cuts"]+=c
    if model is not None:
        assert direct(model)==(0,[])
        print("successful deletion set in original seed (1-based)",tuple(i+1 for i in A),flush=True)
        break
print("joint unrestricted reinsertion results",dict(stats),"seconds",round(monotonic()-start,1),flush=True)

if model is not None:
    G26 = np.zeros((26,26),dtype=bool)
    G26[:25,:25] = model
    for it in range(500):
        if monotonic()>start+282: break
        d = 0 if it==0 else rng.randrange(1,8)
        A = tuple(sorted(rng.sample(range(25),d)))+(25,)
        ans,r,c,big = solve_core(G26,A,min(6,start+283-monotonic()))
        if big is not None:
            assert direct(big)==(0,[])
            break
    print("26-vertex insertion searches",it+1,"last status",ans,flush=True)
```
