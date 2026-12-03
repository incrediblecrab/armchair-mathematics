```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import lcm
import time, hashlib
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=time.monotonic()
V=[(i,j) for j in range(9) for i in range(9-j)]
ix={p:i for i,p in enumerate(V)}
inn=[p for p in V if min(*p,8-sum(p))>0]
edges={}
def tri(a,b,c):
    for p,q,t in ((a,b,c),(b,c,a),(c,a,b)):
        edges.setdefault(tuple(sorted((ix[p],ix[q]))),[]).append(ix[t])
for i,j in V:
    if i+j<8: tri((i,j),(i+1,j),(i,j+1))
    if i+j<7: tri((i+1,j),(i,j+1),(i+1,j+1))
R=np.zeros((84,45),dtype=np.int64)
for s,(e,t) in enumerate((e,t) for e,t in sorted(edges.items()) if len(t)==2):
    R[s,list(e)+t]=[1,1,-1,-1]
RI=R[:,[ix[p] for p in inn]]
paths=[[(i,0) for i in range(9)],[(8-i,i) for i in range(9)],[(0,8-i) for i in range(9)]]
D=np.zeros((3,8,45),dtype=int)
for k,path in enumerate(paths):
    for i,(p,q) in enumerate(zip(path,path[1:])): D[k,i,[ix[p],ix[q]]]=[-1,1]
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
F.sort(); reps=sorted(set(map(canon,F)))
assert (len(F),len(reps))==(8499,781)
H1=[[D[s,b].sum(axis=0) for b in bits] for s in range(3)]
obj=np.random.default_rng(413).random(84); supports={}
for f in F:
    h=sum(H1[s][m] for s,m in enumerate(f))
    x=linprog(obj,A_eq=R.T,b_eq=h,bounds=(0,1),method="highs").x
    S=tuple(np.flatnonzero(x>.5).tolist())
    assert len(S)==f[0].bit_count()*(8-f[0].bit_count()) and np.array_equal(R[list(S)].sum(axis=0),h)
    supports[f]=S

cap=3; top=84*cap; C=[]
def new():
    global top
    top+=1; return top
def th(i,k):
    assert 1<=k<=cap
    return 1+int(i)+84*(int(k)-1)
def atmost(xs,k):
    global top
    q=CardEnc.atmost(lits=xs,bound=k,top_id=top,encoding=EncType.seqcounter)
    top=q.nv; C.extend(q.clauses)
for k in range(2,cap+1):
    for i in range(84): C.append([-th(i,k),th(i,k-1)])
for S in supports.values(): C.append([th(i,1) for i in S])
pairs={}
for i,j in combinations(range(84),2): pairs.setdefault(tuple(R[i]+R[j]),[]).append((i,j))
costs=[]
for s in range(3):
    side=[]
    for i in range(7):
        a,b=pairs[tuple(D[s,i]-D[s,i+1])][0]
        g=new(); side.append(g); C.extend(([-g,-th(a,1)],[-g,-th(b,1)],[g,th(a,1),th(b,1)]))
    cost=[]
    for i,j in combinations(range(8),2):
        w=new(); sub=side[i:j]; C.extend([[-w,v] for v in sub]); C.append([w]+[-v for v in sub]); cost.append(w)
    atmost(cost,9); costs+=cost
atmost(costs,13)
# Exact pair-sum equality implies these threshold implications even at the cap.
for group in pairs.values():
    for A,B in permutations(group,2):
        a,b=A; c,d=B
        for x,y in product(range(cap+1),repeat=2):
            for z in range(cap):
                w=x+y-1-z
                if not 0<=w<cap: continue
                C.append(([-th(a,x)] if x else [])+([-th(b,y)] if y else [])+[th(c,z+1),th(d,w+1)])
sels={}
for f in reps:
    g=new(); sels[f]=g; S=supports[f]
    for i in S: C.append([-g,-th(i,2)])
    for i,j in combinations(S,2): C.append([-g,-th(i,1),-th(j,1)])
solver=Solver(name="g4",bootstrap_with=C)
def add(cl): solver.add_clause(list(map(int,cl)))
seen=set(); prev=None
def move(d):
    # Choose the lexicographically greatest hive among sum maximizers.
    global prev
    d=np.asarray(d,dtype=int)
    if (int(sum(d)),*map(int,d))<(0,)*22: d=-d
    key=tuple(map(int,d))
    if not any(key) or key in seen: return
    seen.add(key); z=RI@d
    if np.min(z)>=-cap:
        add([-th(i,-z[i]) for i in np.flatnonzero(z<0)])
    if np.max(z)<=cap:
        v=new(); add([v]+[-th(i,z[i]) for i in np.flatnonzero(z>0)])
        # Prefix cardinality automaton; remains valid as new displacements arrive.
        a,b=new(),new()
        add([-v,a])
        if prev is not None:
            p,q=prev; add([-p,a]); add([-q,b]); add([-p,-v,b]); add([-q,-v])
        prev=a,b
idx={p:i for i,p in enumerate(inn)}
syms=[]
for perm in permutations(range(3)):
    syms.append(np.array([idx[(q[perm[0]],q[perm[1]])] for i,j in inn for q in [(i,j,8-i-j)]]))
N=[sum(1<<idx[q] for q in ((i+1,j),(i-1,j),(i,j+1),(i,j-1),(i+1,j-1),(i-1,j+1)) if q in idx) for i,j in inn]
layer={1<<i for i in range(21)}; masks=set(); full=(1<<21)-1
for k in range(1,7):
    masks.update(layer); masks.update(full^m for m in layer)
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
ints=[]
for fn in (lambda i,j:i,lambda i,j:j,lambda i,j:i+j):
    v=[fn(*p) for p in inn]
    ints.append({sum(1<<i for i,x in enumerate(v) if a<=x<=b) for a in v for b in v if a<=b})
for a,b,c in product(*ints): masks.add(a&b&c)
for mask in sorted(masks-{0}): move([(mask>>i)&1 for i in range(21)])
initial=len(seen); stats=Counter(); digest=hashlib.sha256()
def record(v): digest.update((repr(v)+"\n").encode())
# A capped SAT assignment need not integrate to hive heights. A Farkas
# certificate learned here excludes its entire inconsistent interval box.
def farkas(z):
    ixu=np.flatnonzero(z<cap); G=np.vstack((R[ixu],-R)); b=np.r_[z[ixu],-z]
    q=linprog(np.ones(len(G)),A_ub=b[None,:],b_ub=[-1],A_eq=G.T,b_eq=np.zeros(45),
              bounds=(0,None),method="highs")
    if not q.success: return False
    fr=[Fraction(float(x)).limit_denominator(10000) for x in q.x]
    den=lcm(*(x.denominator for x in fr))
    if den>10**7: return False
    y=np.array([int(x*den) for x in fr],dtype=np.int64)
    if np.any(y<0) or np.any(y@G) or int(y@b)>=0: return False
    m=len(ixu)
    for pm in syms_r:
        cl=[th(pm[i],z[i]+1) for j,i in enumerate(ixu) if y[j]]
        cl += [-th(pm[i],z[i]) for i in np.flatnonzero(y[m:]) if z[i]]
        add(cl)
    stats["checked Farkas cuts"]+=1
    record(("f",tuple(map(int,ixu)),tuple(map(int,z)),tuple(map(int,y))))
    return True
rd={tuple(a):i for i,a in enumerate(R)}
syms_r=[]
for perm in permutations(range(3)):
    vp=[ix[(q[perm[0]],q[perm[1]])] for i,j in V for q in [(i,j,8-i-j)]]
    syms_r.append([rd[tuple(a[vp])] for a in R])
rng=np.random.default_rng(735)
def enrich(z):
    old=len(seen); coef=[np.ones(21)*10+rng.random(21),-np.ones(21)*10+rng.random(21)]
    coef.extend(rng.normal(size=21) for _ in range(10))
    for j,c in enumerate(coef):
        q=linprog(-c,A_ub=-RI,b_ub=z,bounds=(None,None),method="highs")
        if not q.success: continue
        d=np.rint(q.x).astype(int)
        if np.any(RI@d < -z):
            if j>3: continue
            q=milp(-c,integrality=np.ones(21),bounds=Bounds(-np.inf,np.inf),
                   constraints=LinearConstraint(RI,-z,np.inf),options={"time_limit":0.5})
            if q.x is None: continue
            d=np.rint(q.x).astype(int)
        if not np.any(d) or np.any(RI@d < -z): continue
        for p in syms: move(d[p])
    if len(seen)>old:
        stats["move refinements"]+=1
        return True
    stats["unrefined feasible box"]+=1
    return False

# Prioritize the 312 rank-four facets, where the 16 fixed-rhombus
# equations leave just six free heights per defect. Then revisit other ranks.
prev_uns={"172bb4","1b2b74","0e0e38","0e1c1c","1e2e3a"}
def hx(f): return "".join(f"{m:02x}" for m in f)
todo=sorted(reps,key=lambda f:(hx(f) not in prev_uns,-f[0].bit_count(),f))
uns=set(); unresolved=Counter()
roundno=0
while time.monotonic()-start<258 and roundno<6:
    roundno+=1; processed=0; refinements=0
    for f in todo:
        if f in uns: continue
        if time.monotonic()-start>=258: break
        processed+=1
        solver.conf_budget(1800 if roundno==1 else 6000)
        ans=solver.solve_limited(assumptions=[sels[f]])
        if ans is False:
            uns.add(f); continue
        if ans is None:
            unresolved["SAT budget"]+=1; continue
        mod=set(solver.get_model()); z=np.array([sum(th(i,k) in mod for k in range(1,cap+1)) for i in range(84)])
        if farkas(z) or enrich(z): refinements+=1
    print("Round",roundno,"processed",processed,"new refinements",refinements,
          "excluded by rank",dict(sorted(Counter(f[0].bit_count() for f in uns).items())),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if not processed: break
print("Initial/total displacements:",initial,len(seen),"; refinement statistics:",dict(stats),dict(unresolved))
print("Exclusion list (hex boundary masks):"," ".join(hx(f) for f in sorted(uns)))
print("Checked Farkas data digest:",digest.hexdigest(),"; all other orbits unresolved.")
```
