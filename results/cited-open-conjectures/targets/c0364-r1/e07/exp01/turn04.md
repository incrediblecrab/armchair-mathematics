```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import hashlib, time
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=time.monotonic()
V=[(i,j) for j in range(9) for i in range(9-j)]
ix={p:k for k,p in enumerate(V)}
inner=[p for p in V if min(*p,8-sum(p))>0]
edges={}
def tri(a,b,c):
    for p,q,t in ((a,b,c),(b,c,a),(c,a,b)):
        edges.setdefault(tuple(sorted((ix[p],ix[q]))),[]).append(ix[t])
for i,j in V:
    if i+j<8: tri((i,j),(i+1,j),(i,j+1))
    if i+j<7: tri((i+1,j),(i,j+1),(i+1,j+1))
rh=[(*e,*t) for e,t in sorted(edges.items()) if len(t)==2]
R=np.zeros((84,45),dtype=np.int16)
for s,(a,b,c,d) in enumerate(rh): R[s,[a,b,c,d]]=[1,1,-1,-1]
RI=R[:,[ix[p] for p in inner]]
paths=[[(i,0) for i in range(9)],[(8-j,j) for j in range(9)],[(0,8-j) for j in range(9)]]
D=np.zeros((3,8,45),dtype=np.int16)
for u,path in enumerate(paths):
    for i,(p,q) in enumerate(zip(path,path[1:])): D[u,i,[ix[p],ix[q]]]=[-1,1]
bits=[[i for i in range(8) if m>>i&1] for m in range(256)]
rev=[int(f"{m:08b}"[::-1],2) for m in range(256)]
part=[tuple(reversed([p-t for t,p in enumerate(b)])) for b in bits]
def canon(f):
    return min(tuple(sorted(f)),tuple(sorted(255^rev[m] for m in f)),
               key=lambda v:(v[0].bit_count(),v))
@lru_cache(None)
def lr(a,b,c):
    if any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    tab={}; u=[0]*len(b)
    def go(t):
        if t==len(cells): return 1
        i,j=cells[t]; total=0
        for v in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(b)-1)+1):
            if u[v]==b[v] or (v and u[v]>=u[v-1]): continue
            u[v]+=1; tab[i,j]=v
            total+=go(t+1)
            u[v]-=1; del tab[i,j]
            if total>=2: return 2
        return total
    return go(0)
F=[]
for r in range(1,8):
    ms=[m for m,b in enumerate(bits) if len(b)==r]
    groups={}
    for m in ms: groups.setdefault(sum(part[m]),[]).append(m)
    for i in ms:
        for j in ms:
            if j<i: continue
            for k in groups.get(sum(part[i])+sum(part[j]),()):
                if lr(part[i],part[j],part[k])==1:
                    F.append((i,j,rev[k]))
                    if i!=j: F.append((j,i,rev[k]))
F.sort()
reps=sorted(set(map(canon,F)))
assert (len(F),len(reps))==(8499,781)
H1=[[D[s,b].sum(axis=0) for b in bits] for s in range(3)]
Aeq=R.T.astype(float)
# A deterministic generic objective. No LP infeasibility is used as evidence.
obj=np.random.default_rng(413).random(84)
supports={}
for f in F:
    h=sum(H1[s][m] for s,m in enumerate(f))
    x=linprog(obj,A_eq=Aeq,b_eq=h,bounds=(0,1),method="highs").x
    S=tuple(np.flatnonzero(x>.5).tolist())
    assert len(S)==f[0].bit_count()*(8-f[0].bit_count())
    assert np.array_equal(R[list(S)].sum(axis=0),h)
    supports[f]=S
print("Checked all puzzle identities in",round(time.monotonic()-start,1),"s",flush=True)

# Inner projections: translate a single common-boundary hive by distinct
# integer interior displacements. In a unit-slack puzzle their defect
# locations follow automatically from the translated nonnegative slacks.
# At the hive maximizing the sum of interior heights, no positive move works.
# If three distinct negative moves work, sorting these four hives supplies
# the requested ordered witnesses, even if they occupy different classes.
C=[]; top=168
def var():
    global top
    top+=1
    return top
def atmost(xs,k):
    global top
    if len(xs)<=k: return
    q=CardEnc.atmost(lits=xs,bound=k,top_id=top,encoding=EncType.seqcounter)
    top=q.nv; C.extend(q.clauses)
def threshold(i,k):
    assert k in (1,2)
    return 1+i+84*(k-1)
for i in range(84): C.append([-threshold(i,2),threshold(i,1)])
for S in supports.values(): C.append([threshold(i,1) for i in S])
# Gap zero iff both rhombi in its exact two-term identity have slack zero.
pairs={}
for i,j in combinations(range(84),2):
    pairs.setdefault(tuple(R[i]+R[j]),[]).append((i,j))
gap=[]
for s in range(3):
    side=[]
    for j in range(7):
        a,b=pairs[tuple(D[s,j]-D[s,j+1])][0]
        g=var(); side.append(g)
        C.extend(([-g,-threshold(a,1)],[-g,-threshold(b,1)],
                  [g,threshold(a,1),threshold(b,1)]))
    gap.append(side)
costs=[]
for side in gap:
    cost=[]
    for i in range(7):
        for j in range(i+1,8):
            w=var(); sub=side[i:j]
            C.extend([[-w,v] for v in sub]); C.append([w]+[-v for v in sub])
            cost.append(w)
    atmost(cost,9); costs+=cost
atmost(costs,13)

# Impose all exact two-term slack identities at the truncated thresholds.
def not_state(i,v):
    return ([threshold(i,1)] if v==0 else
            [-threshold(i,1),threshold(i,2)] if v==1 else [-threshold(i,2)])
for group in pairs.values():
    for (a,b),(c,d) in combinations(group,2):
        for x,y,z,w in product(range(3),repeat=4):
            if ((max(x,y)<2 and x+y<z+w) or
                (max(z,w)<2 and z+w<x+y)):
                C.append(not_state(a,x)+not_state(b,y)+not_state(c,z)+not_state(d,w))

# Connected small regions, complements, and every lattice-convex hexagon.
idx={p:i for i,p in enumerate(inner)}
N=[]
for i,j in inner:
    N.append(sum(1<<idx[q] for q in ((i+1,j),(i-1,j),(i,j+1),(i,j-1),(i+1,j-1),(i-1,j+1))
                 if q in idx))
full=(1<<21)-1
layer={1<<i for i in range(21)}; masks=set()
for k in range(1,7):
    masks.update(layer)
    masks.update(full^m for m in layer)
    if k==6: break
    nxt=set()
    for m in layer:
        nb=0; a=m
        while a:
            b=a&-a; nb|=N[b.bit_length()-1]; a-=b
        nb&=~m
        while nb:
            b=nb&-nb; nxt.add(m|b); nb-=b
    layer=nxt
intervals=[]
for fun in (lambda i,j:i,lambda i,j:j,lambda i,j:i+j):
    v=[fun(*p) for p in inner]
    intervals.append({sum(1<<k for k,y in enumerate(v) if a<=y<=b)
                      for a in v for b in v if a<=b})
for a,b,c in product(*intervals): masks.add(a&b&c)
masks.discard(0)
ms=sorted(masks)
down=[]
for off in range(0,len(ms),512):
    B=((np.array(ms[off:off+512])[:,None]>>np.arange(21))&1).astype(np.int16)
    Z=B@RI.T
    for z in Z:
        C.append([-threshold(int(i),-int(z[i])) for i in np.flatnonzero(z<0)])
        v=var(); down.append(v)
        C.append([v]+[-threshold(int(i),int(z[i])) for i in np.flatnonzero(z>0)])
atmost(down,2)
# Each selector covers all single-defect charts of one facet, all permitted
# gap patterns, and arbitrary nonnegative integer gap magnitudes.
selectors={}
for f in reps:
    g=var(); selectors[f]=g; S=supports[f]
    for i in S: C.append([-g,-threshold(i,2)])
    for i,j in combinations(S,2): C.append([-g,-threshold(i,1),-threshold(j,1)])
print("Moves in each direction:",len(ms),"CNF:",top,len(C),
      "elapsed",round(time.monotonic()-start,1),flush=True)

# For each rank, interleave orbits so a hard low-rank query does not starve
# rank four. UNSAT is a sufficient exclusion; SAT here is only a relaxation.
groups=[[f for f in reps if f[0].bit_count()==r] for r in (4,3,2,1)]
todo=[g[i] for i in range(max(map(len,groups))) for g in groups if i<len(g)]
sol=Solver(name="g4",bootstrap_with=C)
out=Counter(); uns=[]; sat_example=None
for f in todo:
    if time.monotonic()-start>265: break
    sol.conf_budget(1800)
    ans=sol.solve_limited(assumptions=[selectors[f]])
    out[(f[0].bit_count(),str(ans))]+=1
    if ans is False: uns.append(f)
    if ans is True and sat_example is None:
        mod=set(sol.get_model())
        z=[int(threshold(i,1) in mod)+int(threshold(i,2) in mod) for i in range(84)]
        sat_example=(f,next(i for i in supports[f] if z[i]),"".join(map(str,z)))
        print("First unresolved capped-slack pattern (not a hive certificate):",sat_example,flush=True)
print("All-gap-pattern facet screen (False=excluded, None=unresolved):",dict(sorted(out.items())),
      "not attempted",len(reps)-sum(out.values()),"elapsed",round(time.monotonic()-start,1))
print("Excluded facets (three 8-bit masks, hex):"," ".join("".join(f"{m:02x}" for m in f) for f in uns))
```
