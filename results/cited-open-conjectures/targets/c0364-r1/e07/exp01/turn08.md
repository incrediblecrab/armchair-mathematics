```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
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
idx={p:i for i,p in enumerate(inn)}
edges=defaultdict(list)
def tri(a,b,c):
    for p,q,t in ((a,b,c),(b,c,a),(c,a,b)):
        edges[tuple(sorted((ix[p],ix[q])))].append(ix[t])
for i,j in V:
    if i+j<8: tri((i,j),(i+1,j),(i,j+1))
    if i+j<7: tri((i+1,j),(i,j+1),(i+1,j+1))
rh=[(*e,*t) for e,t in sorted(edges.items()) if len(t)==2]
R=np.zeros((84,45),dtype=np.int64)
for s,(a,b,c,d) in enumerate(rh): R[s,[a,b,c,d]]=[1,1,-1,-1]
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
    groups=defaultdict(list)
    for m in ms: groups[sum(part[m])].append(m)
    for i in ms:
        for j in ms:
            if j<i: continue
            for k in groups[sum(part[i])+sum(part[j])]:
                if lr(part[i],part[j],part[k])==1:
                    F.append((i,j,rev[k]))
                    if i!=j: F.append((j,i,rev[k]))
F.sort(); reps=set(map(canon,F))
assert len(F)==8499 and len(reps)==781
H1=[[D[s,b].sum(axis=0) for b in bits] for s in range(3)]
obj=np.random.default_rng(413).random(84); supports={}; orbit=defaultdict(list)
for f in F:
    h=sum(H1[s][m] for s,m in enumerate(f))
    x=linprog(obj,A_eq=R.T,b_eq=h,bounds=(0,1),method="highs").x
    S=tuple(np.flatnonzero(x>.5).tolist())
    assert len(S)==f[0].bit_count()*(8-f[0].bit_count()) and np.array_equal(R[list(S)].sum(axis=0),h)
    supports[f]=S; orbit[canon(f)].append(f)

old={
'010180':[1,3,5,7,9,11], '010240':[17,20,23,26,29,32],
'010420':[16,36,39,42,45,48], '010810':[16,35,52,55,58,61],
'020220':[2,20,23,26,29,32,33], '020410':[2,19,39,42,45,48,49],
'020808':[2,19,38,55,58,61,62], '032184':[3,5,16,75,78], '038181':[74,81],
'040408':[4,22,42,45,48,50,62], '051184':[1,5,19,38,54,68,71],
'052182':[1,5,38,54,78], '090948':[17,55,58], '091182':[1,3,41],
'094141':[17,38,54,67,77], '111124':[21,68,71], '111181':[1,3,44],
'111421':[28,39], '112122':[37,54,67,78], '112141':[17,20,21,41,57],
'122121':[57], '212121':[39,40,57]}
rem={tuple(bytes.fromhex(f)):set(s) for f,s in old.items()}
assert all(s<=set(supports[f]) for f,s in rem.items())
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
def beyond_one(S,add):
    for i in S: add([th(j,1+(i==j)) for j in S])
for f,S in supports.items():
    C.append([th(i,1) for i in S])
    if canon(f) not in rem: beyond_one(S,C.append)
rd={tuple(a):i for i,a in enumerate(R)}
syms=[]; syms_r=[]
for perm in permutations(range(3)):
    def tr(p):
        q=(*p,8-sum(p)); return (q[perm[0]],q[perm[1]])
    syms.append(np.array([idx[tr(p)] for p in inn]))
    vp=[ix[tr(p)] for p in V]
    syms_r.append(np.array([rd[tuple(a[vp])] for a in R]))
def assumption(S,s):
    return [th(s,1),-th(s,2)]+[-th(i,1) for i in S if i!=s]
def anchorcut(f,s,add):
    for pm in syms_r:
        add([-x for x in assumption(pm[list(supports[f])],pm[s])])
for f,s in rem.items():
    for u in set(supports[f])-s: anchorcut(f,u,C.append)

pairs=defaultdict(list)
for i,j in combinations(range(84),2): pairs[tuple(R[i]+R[j])].append((i,j))
costs=[]
for s in range(3):
    side=[]
    for i in range(7):
        a,b=pairs[tuple(D[s,i]-D[s,i+1])][0]
        g=new(); side.append(g); C.extend(([-g,-th(a,1)],[-g,-th(b,1)],[g,th(a,1),th(b,1)]))
    cost=[]
    for i,j in combinations(range(8),2):
        w=new(); v=side[i:j]
        C.extend([[-w,k] for k in v]); C.append([w]+[-k for k in v]); cost.append(w)
    atmost(cost,9); costs+=cost
atmost(costs,13)
for group in pairs.values():
    for (a,b),(c,d) in permutations(group,2):
        for x,y in product(range(cap+1),repeat=2):
            for z in range(cap):
                w=x+y-1-z
                if 0<=w<cap:
                    C.append(([-th(a,x)] if x else [])+([-th(b,y)] if y else [])+[th(c,z+1),th(d,w+1)])

# Threshold consequences of nonlocal three-against-three slack identities.
tiny=R.astype(np.int8); groups={}; nident=0
lo={k:[a for a in product(range(k+1),repeat=3) if sum(a)==k] for k in (0,1,2)}
for T in combinations(range(84),3):
    a,b,c=T; row=(tiny[a]+tiny[b]+tiny[c]).tobytes()
    for U in groups.get(row,()):
        if not set(U).isdisjoint(T): continue
        nident+=1
        for left,right in ((T,U),(U,T)):
            for k in (1,2):
                for v in lo[k]:
                    for w in lo[k-1]:
                        C.append([-th(i,u) for i,u in zip(left,v) if u]+
                                 [th(i,u+1) for i,u in zip(right,w)])
    groups.setdefault(row,[]).append(T)
del groups
solver=Solver(name="cadical195",bootstrap_with=C)
def add(cl): solver.add_clause(list(map(int,cl)))
print("Boundary exclusions imported:",781-len(rem),"anchor-defect exclusions:",224-sum(map(len,rem.values())),
      "nonlocal 3:3 identities:",nident,"CNF before moves:",top,len(C),flush=True)
del C

# Balanced, appendable cardinality constraint. A and B have disjoint
# displacement IDs. Parent indicators mean "at least one" and "at least two".
# The two forbidden child patterns enforce at most two throughout the tree.
def combine(A,B):
    a,b=A; c,d=B; u,v=new(),new()
    add([-a,u]); add([-c,u]); add([-a,-c,v])
    if b: add([-b,v]); add([-b,-c])
    if d: add([-d,v]); add([-a,-d])
    return u,v
forest={}
def leaf(v):
    node=(v,0); k=0
    while k in forest:
        node=combine(forest.pop(k),node); k+=1
    forest[k]=node
def seal():
    nodes=list(forest.values())
    if not nodes: return
    root=nodes[0]
    for node in nodes[1:]: root=combine(root,node)

up=set(); down=set(); digest=hashlib.sha256()
def install(sign,mid,need):
    if sign==0:
        k=tuple(need)
        if k in up: return False
        up.add(k); add([-x for x in k])
    else:
        if mid in down: return False
        down.add(mid); v=new(); add([v]+[-x for x in need]); leaf(v)
    return True
# Rank the entire binary family by exact total positive/negative slack debt.
# Select complete cost layers if possible; always keep the query oracle for
# higher layers, so this initialization is not a bound on the search domain.
ids=np.array([[idx.get(V[t],21) for t in rr] for rr in rh]).T
shift=np.arange(21,dtype=np.uint32)[:,None]
N=1<<21
mass=np.zeros((2,N),dtype=np.uint8)
def block(ns):
    X=np.zeros((22,len(ns)),dtype=np.int8); X[:21]=(ns>>shift)&1
    return X[ids[0]]+X[ids[1]]-X[ids[2]]-X[ids[3]]
for off in range(0,N,4096):
    ns=np.arange(off,off+4096,dtype=np.uint32); Z=block(ns)
    mass[0,ns]=np.maximum(-Z,0).sum(axis=0)
    mass[1,ns]=np.maximum(Z,0).sum(axis=0)
mass[:,0]=255
for sign,limit in ((0,36000),(1,18000)):
    hist=np.bincount(mass[sign],minlength=256)[:255]; k=0
    while k+1<255 and np.sum(hist[:k+2])<=limit: k+=1
    selected=np.flatnonzero(mass[sign]<=k)
    for off in range(0,len(selected),2048):
        ns=selected[off:off+2048]
        debt=np.maximum((1 if sign else -1)*block(ns),0)
        for j,mid in enumerate(ns):
            need=[th(i,debt[i,j]) for i in np.flatnonzero(debt[:,j])]
            install(sign,int(mid),need)
    print("Static directions sign",sign,"through exact mass",k,"directions",len(selected),flush=True)
seal()
del mass
print("Initial distinct improvement clauses / descending IDs:",len(up),len(down),
      "elapsed",round(time.monotonic()-start,1),flush=True)

pos=np.arange(N,dtype=np.uint32)
packed=[np.packbits((pos>>i)&1,bitorder="little") for i in range(21)]
zero=np.zeros_like(packed[0]); cols=[packed[idx[p]] if p in idx else zero for p in V]
good=np.empty((2,84,2,len(zero)),dtype=np.uint8)
for s,(a,b,c,d) in enumerate(rh):
    for sign,(i,j,k,l) in enumerate(((a,b,c,d),(c,d,a,b))):
        x,y,u,v=(cols[t] for t in (i,j,k,l))
        good[sign,s,0]=~((~(x|y)&(u|v))|(~(x&y)&u&v))
        good[sign,s,1]=~(~(x|y)&u&v)
rng=np.random.default_rng(824)
pw=1<<np.arange(21)
def binary(z):
    changed=False; addeddown=False
    for sign in (0,1):
        a=np.full(len(zero),255,np.uint8); a[0]=254
        for i in np.flatnonzero(z<2): a &= good[sign,i,z[i]]
        choices=np.flatnonzero(np.unpackbits(a,bitorder="little"))
        if len(choices)>256: choices=rng.choice(choices,256,replace=False)
        if not len(choices): continue
        X=((choices[:,None]>>np.arange(21))&1)
        debt=np.maximum(0,(2*sign-1)*(X@RI.T))
        assert np.all(debt<=z)
        before=len(down)
        for j in np.argsort(debt.sum(axis=1),kind="stable")[:16]:
            accepted=False
            for pm in syms:
                d=X[j,pm]; mid=int(d@pw)
                if sign and mid in down: continue
                need=np.maximum(0,(2*sign-1)*(RI@d))
                accepted|=install(sign,mid,[th(i,need[i]) for i in np.flatnonzero(need)])
            if accepted: digest.update(f"{sign}:{int(choices[j])};".encode())
            changed|=accepted
        if sign and len(down)>before: addeddown=True
    if addeddown: seal()
    return changed
def farkas(z):
    hi=np.flatnonzero(z<cap); G=np.vstack((R[hi],-R)); b=np.r_[z[hi],-z]
    q=linprog(np.ones(len(G)),A_ub=b[None,:],b_ub=[-1],A_eq=G.T,b_eq=np.zeros(45),
              bounds=(0,None),method="highs")
    if not q.success: return False
    fr=[Fraction(float(x)).limit_denominator(10000) for x in q.x]
    den=lcm(*(x.denominator for x in fr))
    if den>10**7: return False
    y=np.array([int(x*den) for x in fr],dtype=np.int64)
    if np.any(y<0) or np.any(y@G) or int(y@b)>=0: return False
    for pm in syms_r:
        add([th(pm[i],z[i]+1) for j,i in enumerate(hi) if y[j]]+
            [-th(pm[i],z[i]) for i in np.flatnonzero(y[len(hi):]) if z[i]])
    digest.update(repr((z.tolist(),y.tolist())).encode()); return True
def mixed(z):
    ds={}
    for s in (1,3,np.inf):
        for c in [np.ones(21)*30+rng.random(21),-np.ones(21)*30+rng.random(21),
                  *rng.normal(size=(8,21))]:
            q=linprog(-c,A_ub=-RI,b_ub=z,bounds=(-s,s),method="highs")
            if not q.success: continue
            d=np.rint(q.x).astype(int)
            if np.any(RI@d < -z):
                q=milp(-c,integrality=np.ones(21),bounds=Bounds(-s,s),
                       constraints=LinearConstraint(RI,-z,np.inf),options={"time_limit":0.2})
                if q.x is None: continue
                d=np.rint(q.x).astype(int)
            if not np.any(d) or np.any(RI@d < -z): continue
            ds[tuple(d)]=np.maximum(0,-RI@d)
            if d.sum()>0: chosen=[tuple(d)]; break
        else:
            if len(ds)<3: continue
            chosen=list(ds)[:3]
        need=np.maximum.reduce([ds[d] for d in chosen])
        assert len(chosen)==3 or sum(chosen[0])>0
        for pm in syms_r: add([-th(pm[i],need[i]) for i in np.flatnonzero(need)])
        digest.update(repr(chosen).encode()); return True
    return False

# Close the shortest outstanding orbits first. On completion, absolute
# boundary slack >=2 becomes available on the entire LR symmetry orbit;
# before completion propagate only geometric images of the anchor cut.
stats=Counter(); finished=[]; initial=sum(map(len,rem.values()))
for epoch in range(1,101):
    queries=[(f,s) for f in sorted(rem,key=lambda f:(len(rem[f]),-f[0].bit_count(),f))
             for s in sorted(rem[f])]
    if not queries or time.monotonic()-start>267: break
    for f,s in queries:
        if time.monotonic()-start>267: break
        ass=assumption(supports[f],s)
        for it in range(5):
            solver.conf_budget(min(24000,3000*epoch))
            ans=solver.solve_limited(assumptions=ass)
            if ans is False:
                rem[f].remove(s); anchorcut(f,s,add)
                if not rem[f]:
                    finished.append(f)
                    for g in orbit[f]: beyond_one(supports[g],add)
                break
            if ans is None:
                stats["conflict budget"]+=1; break
            model=set(solver.get_model())
            z=np.array([sum(th(i,k) in model for k in (1,2,3)) for i in range(84)])
            if binary(z): stats["binary refinements"]+=1
            elif farkas(z): stats["exact Farkas refinements"]+=1
            elif mixed(z): stats["mixed refinements"]+=1
            else:
                stats["relaxation not cut"]+=1; break
            if time.monotonic()-start>267: break
    print("Epoch",epoch,"additional charts closed",initial-sum(map(len,rem.values())),
          "additional complete orbits",len(finished),"seconds",round(time.monotonic()-start,1),flush=True)
print("Remaining anchor defects:",{bytes(f).hex():sorted(s) for f,s in sorted(rem.items()) if s})
print("Total closed facet orbits:",759+len(finished),"/ 781; refinements:",dict(stats),
      "ascending/decreasing atoms",len(up),len(down),"replay digest",digest.hexdigest())
```
