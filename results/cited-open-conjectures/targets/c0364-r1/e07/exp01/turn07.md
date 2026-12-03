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
idx={p:i for i,p in enumerate(inn)}
edges={}
def tri(a,b,c):
    for p,q,t in ((a,b,c),(b,c,a),(c,a,b)):
        edges.setdefault(tuple(sorted((ix[p],ix[q]))),[]).append(ix[t])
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
    groups={}
    for m in ms: groups.setdefault(sum(part[m]),[]).append(m)
    for i in ms:
        for j in ms:
            if j<i: continue
            for k in groups.get(sum(part[i])+sum(part[j]),()):
                if lr(part[i],part[j],part[k])==1:
                    F.append((i,j,rev[k]))
                    if i!=j: F.append((j,i,rev[k]))
F.sort(); reps=set(map(canon,F))
assert len(F)==8499 and len(reps)==781
H1=[[D[s,b].sum(axis=0) for b in bits] for s in range(3)]
obj=np.random.default_rng(413).random(84); supports={}
for f in F:
    h=sum(H1[s][m] for s,m in enumerate(f))
    x=linprog(obj,A_eq=R.T,b_eq=h,bounds=(0,1),method="highs").x
    S=tuple(np.flatnonzero(x>.5).tolist())
    assert len(S)==f[0].bit_count()*(8-f[0].bit_count()) and np.array_equal(R[list(S)].sum(axis=0),h)
    supports[f]=S

targets={tuple(bytes.fromhex(t)) for t in
         "010180 010240 010420 010810 020220 020410 020808 032184 038181 040408 051184 052182 090948 091182 094141 111124 111181 111421 112122 112141 122121 212121".split()}
assert targets<=reps and len(targets)==22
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
for f,S in supports.items():
    C.append([th(i,1) for i in S])
    if canon(f) not in targets:
        # A <=3 counterexample has slack >=2 on all previously closed
        # orbits. This is a boundary consequence, not a local hive symmetry.
        for i in S:
            C.append([th(j,1+(i==j)) for j in S])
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
        w=new(); sub=side[i:j]
        C.extend([[-w,v] for v in sub]); C.append([w]+[-v for v in sub]); cost.append(w)
    atmost(cost,9); costs+=cost
atmost(costs,13)
for group in pairs.values():
    for (a,b),(c,d) in permutations(group,2):
        for x,y in product(range(cap+1),repeat=2):
            for z in range(cap):
                w=x+y-1-z
                if 0<=w<cap:
                    C.append(([-th(a,x)] if x else [])+([-th(b,y)] if y else [])+[th(c,z+1),th(d,w+1)])

# Enumerate ALL 2^21 binary region translations, not just small connected
# masks. Install every one whose total slack requirement is at most five.
# Requirements are compared as integer vectors, not just support masks.
ids=np.array([[idx.get(V[t],21) for t in rr] for rr in rh]).T
shift=np.arange(21,dtype=np.uint32)[:,None]
up=set(); down=Counter()
def key(z):
    return tuple(int(i)+84*(int(z[i])-1) for i in np.flatnonzero(z>0))
for off in range(0,1<<21,4096):
    ns=np.arange(off,off+4096,dtype=np.uint32)
    X=np.zeros((22,len(ns)),dtype=np.int8); X[:21]=(ns>>shift)&1
    Z=X[ids[0]]+X[ids[1]]-X[ids[2]]-X[ids[3]]
    for sign,store in ((-1,up),(1,down)):
        debt=np.maximum(sign*Z,0)
        for j in np.flatnonzero((debt.sum(axis=0)<=5)&(ns!=0)):
            p=key(debt[:,j])
            if sign==-1: up.add(p)
            else: down[p]+=1
def weaker(p):
    choices=[(None,)+tuple((a%84)+84*k for k in range(1+a//84)) for a in p]
    for v in product(*choices):
        yield tuple(x for x in v if x is not None)
def weight(p): return sum(1+a//84 for a in p)
ban=set()
for p in sorted(up,key=lambda p:(weight(p),p)):
    if not any(w in ban for w in weaker(p)):
        ban.add(p); C.append([-1-i for i in p])
desc=[]
for p in sorted(down,key=lambda p:(weight(p),p)):
    ws=list(weaker(p))
    if any(w in ban for w in ws): continue
    if sum(down.get(w,0) for w in ws)>=3:
        ban.add(p); C.append([-1-i for i in p]); continue
    for _ in range(down[p]):
        v=new(); C.append([v]+[-1-i for i in p]); desc.append(v)
# Balanced threshold tree: no linear propagation chain through thousands
# of moves. At every node one/two attainable children imply one/two moves.
def tree(vs):
    if len(vs)==1: return (vs[0],None)
    m=len(vs)//2
    a,b=tree(vs[:m]); c,d=tree(vs[m:]); u,v=new(),new()
    C.extend(([-a,u],[-c,u],[-a,-c,v]))
    if b: C.extend(([-b,v],[-b,-c]))
    if d: C.extend(([-d,v],[-a,-d]))
    return u,v
if desc: tree(desc)
print("Static move debts: ascending",len(up),"descending",len(down),
      "minimal forbidden",len(ban),"other descending moves",len(desc),
      "initial CNF",top,len(C),"seconds",round(time.monotonic()-start,1),flush=True)

solver=Solver(name="cadical195",bootstrap_with=C)
def add(cl): solver.add_clause(list(map(int,cl)))
rd={tuple(a):i for i,a in enumerate(R)}
syms=[]; syms_r=[]
for perm in permutations(range(3)):
    def tr(p):
        q=(*p,8-sum(p)); return (q[perm[0]],q[perm[1]])
    syms.append(np.array([idx[tr(p)] for p in inn]))
    vp=[ix[tr(p)] for p in V]
    syms_r.append(np.array([rd[tuple(a[vp])] for a in R]))

# On a candidate capped assignment, recover the whole binary displacement
# fiber with 2^21 bits. Learn short clauses directly from 1 improving or 3
# distinct translates, without introducing more cardinality variables.
pos=np.arange(1<<21,dtype=np.uint32)
packed=[np.packbits((pos>>i)&1,bitorder="little") for i in range(21)]
zero=np.zeros_like(packed[0]); cols=[packed[idx[p]] if p in idx else zero for p in V]
good=np.empty((2,84,2,len(zero)),dtype=np.uint8)
for s,(a,b,c,d) in enumerate(rh):
    for sign,(i,j,k,l) in enumerate(((a,b,c,d),(c,d,a,b))):
        x,y,u,v=(cols[t] for t in (i,j,k,l))
        good[sign,s,0]=~((~(x|y)&(u|v))|(~(x&y)&u&v))
        good[sign,s,1]=~(~(x|y)&u&v)
rng=np.random.default_rng(357)
learned=set()
cert=[]
def forbid(req,ds):
    assert np.min(req)>=0 and np.max(req)<=cap
    ds=[np.asarray(d,dtype=int) for d in ds]
    assert all(np.all(RI@d>=-req) for d in ds)
    assert (len(ds)==1 and sum(ds[0])>0) or (len({tuple(d) for d in ds})>=3 and all(np.any(d) for d in ds))
    n=0
    for pm in syms_r:
        p=tuple(sorted(th(pm[i],req[i]) for i in np.flatnonzero(req)))
        if p not in learned:
            learned.add(p); add([-x for x in p]); n+=1
    if n: cert.append(("d",[d.tolist() for d in ds]))
    return n
def binary(z):
    ret=0
    for sign in (0,1):
        a=np.full(len(zero),255,np.uint8); a[0]=254
        for i in np.flatnonzero(z<2): a &= good[sign,i,z[i]]
        choices=np.flatnonzero(np.unpackbits(a,bitorder="little"))
        if len(choices)>256: choices=rng.choice(choices,256,replace=False)
        if not len(choices): continue
        X=((choices[:,None]>>np.arange(21))&1)*(1-2*sign)
        debt=np.maximum(0,-X@RI.T)
        assert np.all(debt<=z)
        order=np.argsort(np.sum(debt,axis=1),kind="stable")[:24]
        if sign==0:
            for j in order[:10]: ret+=forbid(debt[j],[X[j]])
        elif len(order)>=3:
            triples=[]
            for a,b,c in combinations(order,3):
                w=np.maximum(np.maximum(debt[a],debt[b]),debt[c])
                triples.append((int(w.sum()),int(a),int(b),int(c)))
            for _,a,b,c in sorted(triples)[:20]:
                ret+=forbid(np.maximum(np.maximum(debt[a],debt[b]),debt[c]),[X[a],X[b],X[c]])
    return ret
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
    K=[(int(i),int(z[i]),int(y[j])) for j,i in enumerate(hi) if y[j]]
    J=[(int(i),int(z[i]),int(y[len(hi)+i])) for i in range(84) if y[len(hi)+i]]
    for pm in syms_r: add([th(pm[i],v+1) for i,v,_ in K]+[-th(pm[i],v) for i,v,_ in J if v])
    cert.append(("f",K,J)); return True
def mixed(z):
    dirs={}
    for scale in (1,2,4,None):
        cvec=[np.ones(21)*30+rng.random(21),-np.ones(21)*30+rng.random(21)]
        cvec.extend(rng.normal(size=21) for _ in range(10))
        for c in cvec:
            bd=(None,None) if scale is None else (-scale,scale)
            q=linprog(-c,A_ub=-RI,b_ub=z,bounds=bd,method="highs")
            if not q.success: continue
            d=np.rint(q.x).astype(int)
            if np.any(RI@d < -z):
                s=np.inf if scale is None else scale
                q=milp(-c,integrality=np.ones(21),bounds=Bounds(-s,s),
                       constraints=LinearConstraint(RI,-z,np.inf),options={"time_limit":0.25})
                if q.x is None: continue
                d=np.rint(q.x).astype(int)
            if not np.any(d) or np.any(RI@d < -z): continue
            debt=np.maximum(0,-RI@d)
            if sum(d)>0: return forbid(debt,[d])
            dirs[tuple(d)]=debt
        if len(dirs)>=3:
            triples=list(combinations(dirs,3))
            triple=min(triples,key=lambda t:int(np.maximum.reduce([dirs[d] for d in t]).sum()))
            return forbid(np.maximum.reduce([dirs[d] for d in triple]),triple)
    return 0

def hx(f): return bytes(f).hex()
queries=sorted([(f,s) for f in targets for s in supports[f]],key=lambda t:(-t[0][0].bit_count(),t[0],t[1]))
closed=set(); stats=Counter()
for epoch,budget in enumerate((1200,3000,6500,15000,30000),1):
    for f,s in queries:
        if time.monotonic()-start>267: break
        if (f,s) in closed: continue
        S=supports[f]
        ass=[th(s,1),-th(s,2)]+[-th(i,1) for i in S if i!=s]
        for attempt in range(3):
            solver.conf_budget(budget)
            ans=solver.solve_limited(assumptions=ass)
            if ans is False:
                closed.add((f,s))
                # Valid for this sum-maximizing anchor even before the
                # other defects of its facet have been excluded.
                add([-a for a in ass])
                break
            if ans is None:
                stats["budget"]+=1; break
            model=set(solver.get_model())
            z=np.array([sum(th(i,k) in model for k in range(1,4)) for i in range(84)])
            if binary(z): stats["binary models cut"]+=1
            elif farkas(z): stats["Farkas models cut"]+=1
            elif mixed(z): stats["mixed models cut"]+=1
            else:
                stats["unrefined"]+=1; break
            if time.monotonic()-start>267: break
    rem={f:[s for s in supports[f] if (f,s) not in closed] for f in targets}
    print("Epoch",epoch,"closed charts",len(closed),"/",len(queries),"complete orbits",
          sum(not x for x in rem.values()),"seconds",round(time.monotonic()-start,1),flush=True)
    if len(closed)==len(queries) or time.monotonic()-start>267: break
print("Unresolved maximizing-hive defect IDs by orbit:",{hx(f):v for f,v in sorted(rem.items()) if v})
print("New complete orbits:"," ".join(hx(f) for f,v in sorted(rem.items()) if not v))
print("Refinements:",dict(stats),"clauses from move orbits",len(learned))
import base64,zlib,json
data=base64.b85encode(zlib.compress(json.dumps(cert,separators=(",",":")).encode(),9)).decode()
print("Reconstruction refinements B85 length",len(data),"sha256",hashlib.sha256(data.encode()).hexdigest())
if len(data)<=12000: print("B85:",data)
```
