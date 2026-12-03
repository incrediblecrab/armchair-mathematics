```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from math import prod
from time import monotonic
import hashlib
import numpy as np
from pysat.solvers import Solver

start = monotonic()
V = tuple(range(16))
def alpha(x): return ((x << 1) ^ (11 if x & 4 else 0)) & 7
G, lin = [], list(V)
for _ in range(7):
    G.extend(tuple(x ^ t for x in lin) for t in V)
    lin = [(x & 8) | alpha(x & 7) for x in lin]
def rot(c):
    k = c.index(min(c))
    return c[k:] + c[:k]
def orbits(k):
    ix, reps, raw = {}, [], []
    for s in combinations(V,k):
        if any(a^b^c^d == 0 for a,b,c,d in combinations(s,4)): continue
        for tail in permutations(s[1:]):
            c = s[:1]+tail
            if c in ix: continue
            o = [rot(tuple(h[x] for x in c)) for h in G]
            assert len(set(o)) == 112
            ix.update(dict.fromkeys(o,len(reps)))
            reps.append(c); raw.extend(o)
    return ix,reps,raw
ri,rr,_ = orbits(4)
ci,cr,raw = orbits(5)
def groups(R):
    S = sorted(set(tuple(sorted(c)) for c in R))
    return S,[S.index(tuple(sorted(c))) for c in R]
rs,rg = groups(rr)
cs,cg = groups(cr)
F = [tuple(ri[rot(c[:k]+c[k+1:])] for k in range(5)) for c in cr]
P = np.tile(np.arange(16,dtype=np.uint8),(len(raw),1))
for i,c in enumerate(raw): P[i,list(c)] = c[1:]+c[:1]
N = len(cr)
D = [set() for i in cr]
bad = set()
for i in range(N):
    close = np.flatnonzero(np.count_nonzero(P != P[112*i],axis=1)<5)
    for k in close:
        if k == 112*i: continue
        j = int(k)//112
        if j==i: bad.add(i)
        else: D[i].add(j)
byrow = [[i for i,f in enumerate(F) if r in f] for r in range(90)]
for row in byrow:
    for i in row: D[i].update(j for j in row if j!=i)
assert bad == {i for i,f in enumerate(F) if len(set(f))<5} and len(bad)==48
assert all(i in D[j] for i in range(N) for j in D[i])
cols = [[i for i in range(N) if cg[i]==g and i not in bad] for g in range(24)]
packs,weights = [],[]
for g,L in enumerate(cols):
    layers = [[()]]
    while True:
        t = [u+(j,) for u in layers[-1] for j in L if (not u or j>u[-1]) and all(j not in D[i] for i in u)]
        if not t: break
        layers.append(t)
    packs.append(layers)
    weights.append(sum(1<<(6*rg[r]) for r in F[L[0]]))
    assert all(weights[g]==sum(1<<(6*rg[r]) for r in F[i]) for i in L)
A = [j for j,s in enumerate(cs) if sum(v>=8 for v in s) in (1,4)]
B = [j for j in range(24) if j not in A]
unit = sum(1<<(6*i) for i in range(15))
def partial(gs,total):
    gs = sorted(gs,key=lambda g:(len(packs[g]),-weights[g]))
    suffix = [0]*(len(gs)+1)
    for i in reversed(range(len(gs))): suffix[i]=suffix[i+1]+len(packs[gs[i]])-1
    def dfs(i,left,w,p):
        if not left:
            yield w,p
            return
        if left>suffix[i]: return
        g=gs[i]
        for k in range(max(0,left-suffix[i+1]),min(left,len(packs[g])-1)+1):
            t=w+k*weights[g]
            if not ((t+25*unit)&(32*unit)):
                yield from dfs(i+1,left-k,t,p|(k<<(3*g)))
    yield from dfs(0,total,0,0)
tab=defaultdict(list)
for w,p in partial(A,6): tab[w].append(p)
allp=[p|q for w,p in partial(B,12) for q in tab.get(6*unit-w,())]
pw=[1]
for _ in range(6): pw.append(alpha(pw[-1]))
sq={0:0,**{x:pw[2*k%7] for k,x in enumerate(pw)}}
fro=[ci[rot(tuple((v&8)|sq[v&7] for v in c))] for c in cr]
inv=[ci[rot(c[::-1])] for c in cr]
sg=[cg[fro[cg.index(g)]] for g in range(24)]
def k_at(p,g): return (p>>(3*g))&7
def tr(p): return sum(k_at(p,g)<<(3*sg[g]) for g in range(24))
profiles=sorted(p for p in allp if p==min(p,tr(p),tr(tr(p))))
assert (len(allp),len(profiles))==(987,363)
print("independently rebuilt",len(profiles),"profiles; seconds",round(monotonic()-start,2),flush=True)

# Exactly one compatible pack per active unoriented support. Unlike a global
# guarded cardinality encoding, each solver sees only this profile's domains.
def instance(p):
    gs=[g for g in range(24) if k_at(p,g)]
    dom={g:packs[g][k_at(p,g)] for g in gs}
    seedgroup=min(gs,key=lambda g:(len(dom[g]),g))
    dom[seedgroup]=[u for u in dom[seedgroup] if u<=tuple(sorted(inv[i] for i in u))]
    allowed={i for g in gs for u in dom[g] for i in u}
    cnf=[]
    for row in byrow:
        cnf.append([i+1 for i in row if i in allowed])
    for i in sorted(allowed):
        cnf.extend([-(i+1),-(j+1)] for j in D[i] if j>i and j in allowed)
    top=N
    ids={}
    def oneof(L):
        nonlocal top
        cnf.append(L)
        if len(L)<=6:
            cnf.extend([-a,-b] for a,b in combinations(L,2))
        else:
            prev=None
            for i,a in enumerate(L):
                if prev is not None: cnf.append([-a,-prev])
                if i+1<len(L):
                    top+=1
                    cnf.append([-a,top])
                    if prev is not None: cnf.append([-prev,top])
                    prev=top
    for g in gs:
        L=dom[g]
        if k_at(p,g)==1:
            vv=[u[0]+1 for u in L]
        else:
            vv=list(range(top+1,top+len(L)+1)); top+=len(L)
            for v,u in zip(vv,L):
                cnf.extend([-v,i+1] for i in u)
            for i in cols[g]:
                if i in allowed: cnf.append([-i-1,*[v for v,u in zip(vv,L) if i in u]])
        ids[g]=vv
        oneof(vv)
    # Binary support clauses enforce arc consistency for small compatibility
    # lists, including cases where *every* pack in a neighboring group fails.
    bm={i:sum(1<<j for j in D[i]) for i in allowed}
    masks={g:[sum(1<<i for i in u) for u in dom[g]] for g in gs}
    for g in gs:
        for a,u in zip(ids[g],dom[g]):
            block=0
            for i in u: block |= bm[i]
            for h in gs:
                if h==g: continue
                ok=[v for v,m in zip(ids[h],masks[h]) if not block&m]
                if len(ok)<=min(12,len(ids[h])//2):
                    cnf.append([-a,*ok])
    return cnf,allowed,ids[seedgroup]

def verify(seed):
    assert len(seed)==18 and sorted(x for i in seed for x in F[i])==list(range(90))
    E=np.concatenate([P[112*i:112*i+112] for i in seed])
    H=Counter()
    for i in seed: H.update(map(int,np.count_nonzero(E!=P[112*i],axis=1)))
    assert H[0]==18 and min(x for x in H if x)>4
    print("SEED",[cr[i] for i in seed],"distance histogram for 18 representatives",sorted(H.items()),flush=True)
    raise SystemExit

pending=profiles
proved=set()
for solvername,budget in [('cadical195',30000),('glucose42',150000),('cadical195',1200000)]:
    nextp=[]
    for idx,p in enumerate(pending):
        if monotonic()-start>252:
            nextp.extend(pending[idx:])
            break
        cnf,allowed,anchor=instance(p)
        with Solver(name=solvername,bootstrap_with=cnf) as s:
            s.conf_budget(budget)
            res=s.solve_limited()
            if res:
                model=set(s.get_model())
                verify(sorted(i for i in allowed if i+1 in model))
            if res is None: nextp.append(p)
            else: proved.add(p)
        if len(proved)%75==0 and res is False:
            print("proved",len(proved),"seconds",round(monotonic()-start,1),flush=True)
    pending=nextp
    print("pass",solvername,budget,"proved total",len(proved),"remaining",len(pending),
          "elapsed",round(monotonic()-start,2),flush=True)
    if not pending or monotonic()-start>252: break
print("pending profile integers",pending,flush=True)
print("SHA256 of sorted proved decimal profiles separated by newlines (no trailing newline)",
      hashlib.sha256("\n".join(map(str,sorted(proved))).encode()).hexdigest(),flush=True)
```
