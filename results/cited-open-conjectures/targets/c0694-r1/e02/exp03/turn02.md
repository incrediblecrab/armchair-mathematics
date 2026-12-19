```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from time import monotonic
import os, pickle
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

folder = "/tmp/s16-local-agzsx7fz"
path = os.path.join(folder, "matrix.pkl")
if os.path.isfile(path):
    with open(path, "rb") as f:
        rr,cr,faces,bad,pairs,frob,inv = pickle.load(f)
else:
    import numpy as np
    from tempfile import mkdtemp
    folder = mkdtemp(prefix="s16-local-")
    V = tuple(range(16))
    def alpha(x): return ((x<<1) ^ (11 if x&4 else 0)) & 7
    G,lin = [],list(V)
    for k in range(7):
        G.extend(tuple(x^t for x in lin) for t in V)
        lin = [(x&8)|alpha(x&7) for x in lin]
    def rot(c):
        i = c.index(min(c))
        return c[i:]+c[:i]
    def orbs(k):
        ids,reps,raw = {},[],[]
        for s in combinations(V,k):
            if any(a^b^c^d==0 for a,b,c,d in combinations(s,4)): continue
            for t in permutations(s[1:]):
                c = s[:1]+t
                if c in ids: continue
                orb = [rot(tuple(g[i] for i in c)) for g in G]
                ids.update(dict.fromkeys(orb,len(reps)))
                reps.append(c); raw.extend(orb)
        return ids,reps,raw
    ri,rr,_ = orbs(4)
    ci,cr,raw = orbs(5)
    faces = [[ri[rot(c[:k]+c[k+1:])] for k in range(5)] for c in cr]
    bad,pairs = set(),set()
    P = np.tile(np.arange(16,dtype=np.uint8),(len(raw),1))
    for j,c in enumerate(raw): P[j,list(c)] = c[1:]+c[:1]
    for i in range(len(cr)):
        for t in np.flatnonzero(np.count_nonzero(P!=P[112*i],axis=1)<5):
            if t==112*i: continue
            j = int(t)//112
            if i==j: bad.add(i)
            else: pairs.add(tuple(sorted((i,j))))
    for row in range(len(rr)):
        pairs.update(combinations([i for i,f in enumerate(faces) if row in f],2))
    bad.update(i for i,f in enumerate(faces) if len(set(f))<5)
    pw = [1]
    for _ in range(6): pw.append(alpha(pw[-1]))
    sq = {0:0,**{x:pw[2*k%7] for k,x in enumerate(pw)}}
    frob = [ci[rot(tuple((v&8)|sq[v&7] for v in c))] for c in cr]
    inv = [ci[rot(c[::-1])] for c in cr]
    with open(os.path.join(folder,"matrix.pkl"),"wb") as f:
        pickle.dump((rr,cr,faces,bad,pairs,frob,inv),f)

start = monotonic()
def groups(reps):
    keys = sorted({tuple(sorted(c)) for c in reps})
    idx = {s:i for i,s in enumerate(keys)}
    return keys,[idx[tuple(sorted(c))] for c in reps]
rs,rg = groups(rr)
cs,cg = groups(cr)
assert (len(rs),len(cs))==(15,24)
cols = [[i for i in range(len(cr)) if cg[i]==g and i not in bad] for g in range(24)]
assert all(rg.count(j)==6 for j in range(15)) and all(cg.count(j)==24 for j in range(24))

# Enumerate the actually compatible packs on each individual support orbit.
packs = []
weights = []
for g in range(24):
    L = cols[g]
    out = [[()]]
    for k in range(1,6):
        layer = [u+(j,) for u in out[-1] for j in L
                 if (not u or j>u[-1]) and all((i,j) not in pairs for i in u)]
        if not layer: break
        out.append(layer)
    assert len(out)<=5
    packs.append(out)
    weights.append(sum(1<<(6*rg[r]) for r in faces[L[0]]))
    assert all(weights[-1]==sum(1<<(6*rg[r]) for r in faces[j]) for j in L)
print("support matrix 15 x 24; compatible pack-size histograms:",
      sorted(Counter(tuple(map(len,p)) for p in packs).items()),flush=True)
A = [j for j,s in enumerate(cs) if sum(v>=8 for v in s) in (1,4)]
B = [j for j in range(24) if j not in A]
assert (len(A),len(B))==(8,16)

# Every pure-layer row orbit must be covered. It has six cycle orientations,
# and each (4,1)-support contributes exactly one, so its counts sum to six.
# The other 16 support-orbit counts sum to twelve. Join their exact partial
# incidence vectors, counting repeated faces with multiplicity.
unit = sum(1<<(6*r) for r in range(15))
cap,offset,sign = 6*unit,25*unit,32*unit
def partial(groups,total):
    groups = sorted(groups,key=lambda g:(len(packs[g]),-weights[g]))
    suffix = [0]*(len(groups)+1)
    for i in reversed(range(len(groups))):
        suffix[i]=suffix[i+1]+len(packs[groups[i]])-1
    def dfs(i,left,w,code):
        if not left:
            yield w,code
            return
        if left>suffix[i]: return
        g=groups[i]
        for k in range(max(0,left-suffix[i+1]),min(left,len(packs[g])-1)+1):
            t=w+k*weights[g]
            if not ((t+offset)&sign):
                yield from dfs(i+1,left-k,t,code|(k<<(3*g)))
    yield from dfs(0,total,0,0)
table=defaultdict(list)
for w,code in partial(A,6): table[w].append(code)
profiles=[]
nb=0
for w,code in partial(B,12):
    nb+=1
    profiles.extend(code|a for a in table.get(cap-w,()))
print("partial profiles (4,1) and (3,2):",sum(map(len,table.values())),nb,
      "complete unoriented profiles:",len(profiles),flush=True)

sigma=[cg[frob[cg.index(g)]] for g in range(24)]
def transform(code):
    return sum(((code>>(3*g))&7)<<(3*sigma[g]) for g in range(24))
profileset=set(profiles)
assert all(transform(p) in profileset for p in profiles)
profiles=[p for p in profiles if p==min(p,transform(p),transform(transform(p)))]
def unpack(p): return [(p>>(3*g))&7 for g in range(24)]
from math import prod
profiles.sort(key=lambda p:prod(len(packs[g][k]) for g,k in enumerate(unpack(p))))
print("profiles modulo Frobenius:",len(profiles),"multiplicity-pattern histogram:",
      sorted(Counter(tuple(sorted(Counter(unpack(p)).items())) for p in profiles).items())[:60],
      "preparation seconds",round(monotonic()-start,2),flush=True)
with open(os.path.join(folder,"profiles.pkl"),"wb") as f:
    pickle.dump((cs,cg,cols,packs,profiles),f)
print("cache",folder,flush=True)

if profiles:
    pool=IDPool(start_from=577)
    clauses=[[-i-1] for i in bad]
    byrow=[[i for i,f in enumerate(faces) if r in f and i not in bad] for r in range(90)]
    clauses.extend([[i+1 for i in row] for row in byrow])
    clauses.extend([[-i-1,-j-1] for i,j in pairs if i not in bad and j not in bad])
    selectors={}
    for g,Pg in enumerate(packs):
        for k,L in enumerate(Pg):
            s=selectors[g,k]=pool.id()
            for cl in CardEnc.equals(lits=[j+1 for j in cols[g]],bound=k,
                                     vpool=pool,encoding=EncType.seqcounter).clauses:
                clauses.append([-s,*cl])
            if k>=2:
                options=[]
                for u in L:
                    h=pool.id(); options.append(h)
                    clauses.extend([[-h,j+1] for j in u])
                clauses.append([-s,*options])
                for j in cols[g]:
                    clauses.append([-s,-j-1,*[h for h,u in zip(options,L) if j in u]])
    solved=unknown=0
    pending=[]
    with Solver(name="cadical195",bootstrap_with=clauses) as solver:
        for i,p in enumerate(profiles):
            if monotonic()-start>235:
                pending.extend(profiles[i:])
                break
            assumptions=[selectors[g,k] for g,k in enumerate(unpack(p))]
            solver.conf_budget(18000)
            res=solver.solve_limited(assumptions=assumptions)
            if res is None:
                unknown+=1; pending.append(p)
            elif res is False: solved+=1
            else:
                model=set(solver.get_model())
                seed=[j for j in range(576) if j+1 in model]
                assert len(seed)==18 and sorted(r for j in seed for r in faces[j])==list(range(90))
                assert not bad.intersection(seed) and not any(q in pairs for q in combinations(seed,2))
                print("SEED",[cr[j] for j in seed],"profile",unpack(p),flush=True)
                with open(os.path.join(folder,"seed.pkl"),"wb") as f: pickle.dump([cr[j] for j in seed],f)
                break
    print("proved infeasible",solved,"budget-limited",unknown,"pending",len(pending),
          "elapsed",round(monotonic()-start,2),flush=True)
    with open(os.path.join(folder,"pending.pkl"),"wb") as f: pickle.dump(pending,f)
```
