```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
import hashlib, time
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start=time.monotonic()
V=[(i,j) for j in range(9) for i in range(9-j)]
ix={p:i for i,p in enumerate(V)}
inn=[p for p in V if min(*p,8-sum(p))>0]
edges=defaultdict(list)
def tri(a,b,c):
    for p,q,t in ((a,b,c),(b,c,a),(c,a,b)):
        edges[tuple(sorted((ix[p],ix[q])))].append(ix[t])
for i,j in V:
    if i+j<8: tri((i,j),(i+1,j),(i,j+1))
    if i+j<7: tri((i+1,j),(i,j+1),(i+1,j+1))
rh=[(*e,*t) for e,t in sorted(edges.items()) if len(t)==2]
R=np.zeros((84,45),dtype=int)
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
assert len(F)==8499
H1=[[D[s,b].sum(axis=0) for b in bits] for s in range(3)]
obj=np.random.default_rng(413).random(84); supports={}; orbit=defaultdict(list)
for f in sorted(F):
    h=sum(H1[s][m] for s,m in enumerate(f))
    x=linprog(obj,A_eq=R.T,b_eq=h,bounds=(0,1),method="highs").x
    S=tuple(np.flatnonzero(x>.5).tolist())
    assert len(S)==f[0].bit_count()*(8-f[0].bit_count()) and np.array_equal(R[list(S)].sum(axis=0),h)
    supports[f]=S; orbit[canon(f)].append(f)
old={'010180':[1,3,5,7,9], '010240':[17,20,23,26,29], '010420':[36,39,42,45],
     '010810':[52,55,58,61], '020220':[20,23,26,29,33], '020410':[39,42,45,48,49],
     '020808':[2,19,38,55,58,61,62], '040408':[4,22,42,45,48,50,62]}
rem={tuple(bytes.fromhex(f)):set(s) for f,s in old.items()}
cap=4; top=84*cap; C=[]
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
def beyond(S,add):
    for i in S: add([th(j,1+(i==j)) for j in S])
for f,S in supports.items():
    C.append([th(i,1) for i in S])
    if canon(f) not in rem: beyond(S,C.append)
rd={tuple(a):i for i,a in enumerate(R)}
syms=[]
for perm in permutations(range(3)):
    def tr(p):
        q=(*p,8-sum(p)); return (q[perm[0]],q[perm[1]])
    vp=[ix[tr(p)] for p in V]
    syms.append(np.array([rd[tuple(a[vp])] for a in R]))
def assumption(S,s):
    return [th(s,1),-th(s,2)]+[-th(i,1) for i in S if i!=s]
def anchorcut(f,s,add):
    for pm in syms: add([-x for x in assumption(pm[list(supports[f])],pm[s])])
for f,ss in rem.items():
    for s in set(supports[f])-ss: anchorcut(f,s,C.append)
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
solver=Solver(name="cadical195",bootstrap_with=C)
def add(cl): solver.add_clause(list(map(int,cl)))
del C

# Project the complete little displacement cube by variable elimination on
# the primal graph of the 84 inequalities. No individual displacement list
# or sampled column configurations are used by this counting circuit.
scopes=[tuple(np.flatnonzero(a).tolist()) for a in RI]
def ordering():
    rng=np.random.default_rng(167)
    best=None
    for _ in range(180):
        adj=[set() for _ in range(21)]
        for scope in scopes:
            for i,j in combinations(scope,2): adj[i].add(j); adj[j].add(i)
        avail=set(range(21)); order=[]; bags=[]
        while avail:
            def score(v):
                ns=adj[v]
                missing=sum(b not in adj[a] for a,b in combinations(ns,2))
                return (missing,len(ns),rng.random())
            u=min(avail,key=score); ns=adj[u].copy()
            bags.append(len(ns)); order.append(u); avail.remove(u)
            for v in ns: adj[v].remove(u); adj[v].update(ns-{v})
        cand=(max(bags),sum(3**k for k in bags),order)
        if best is None or cand<best: best=cand
    return best
width,work,order=ordering()
print("Elimination width",width,"sum of ternary factor sizes",work,"order",order,flush=True)

# Constants: -1=true, 0=false; other values are positive SAT atoms.
# Forward implications suffice: an upper bound on the output is imposed.
gatecache={}
def gate(xs,is_and):
    if (0 if is_and else -1) in xs: return 0 if is_and else -1
    vs=tuple(sorted(set(x for x in xs if x>0)))
    if not vs: return -1 if is_and else 0
    if len(vs)==1: return vs[0]
    key=(is_and,vs)
    if key not in gatecache:
        u=new(); gatecache[key]=u
        if is_and: add([u]+[-v for v in vs])
        else:
            for v in vs: add([-v,u])
    return gatecache[key]
def AND(*vs): return gate(vs,True)
def OR(*vs): return gate(vs,False)
def multiply(a,b,K):
    ret=[]
    for k in range(1,K+1):
        cs=[]
        for i in range(1,min(k,len(a))+1):
            j=(k+i-1)//i
            if j<=len(b): cs.append(AND(a[i-1],b[j-1]))
        v=OR(*cs)
        if not v: break
        ret.append(v)
    return tuple(ret)
def plus(a,b,K):
    out=[]
    for k in range(1,K+1):
        cs=[]
        if k<=len(a): cs.append(a[k-1])
        if k<=len(b): cs.append(b[k-1])
        for i in range(max(1,k-len(b)),min(k-1,len(a))+1):
            cs.append(AND(a[i-1],b[k-i-1]))
        v=OR(*cs)
        if not v: break
        out.append(v)
    return tuple(out)
def build(vals,K):
    factors=[]
    for i,sc in enumerate(scopes):
        arr={}
        for key in product(*[vals[u] for u in sc]):
            need=-sum(RI[i,u]*d for u,d in zip(sc,key))
            arr[key]=((-1 if need<=0 else th(i,need)),)
        factors.append((sc,arr))
    for u in order:
        grp=[a for a in factors if u in a[0]]
        factors=[a for a in factors if u not in a[0]]
        sc=tuple(sorted(set(w for a,_ in grp for w in a)-{u}))
        loc={v:i for i,v in enumerate(sc+(u,))}
        gs=[(tuple(loc[v] for v in a),dt) for a,dt in grp]
        newarr={}
        for key in product(*[vals[v] for v in sc]):
            total=()
            for d in vals[u]:
                full=key+(d,)
                guard=[]; other=[]
                for where,dt in gs:
                    v=dt[tuple(full[i] for i in where)]
                    if len(v)==1: guard.append(v[0])
                    elif not v: guard.append(0)
                    else: other.append(v)
                p=(AND(*guard),)
                for v in other: p=multiply(p,v,K)
                total=plus(total,p,K)
            newarr[key]=total
        factors.append((sc,newarr))
    p=(-1,)
    for sc,dt in factors:
        assert not sc
        p=multiply(p,dt[()],K)
    assert len(p)==K and p[-1]>0
    return p[-1]
# A sum maximizer admits no nonzero upward binary translation. Every anchor
# in a <=3 fiber admits at most three ternary translations INCLUDING zero.
bup=build([(0,1)]*21,2); add([-bup])
bdown=build([(0,-1)]*21,4); add([-bdown])
print("All binary cube counts compiled:",top,"variables; gates",len(gatecache),
      "elapsed",round(time.monotonic()-start,1),flush=True)

def query(budget,deadline):
    stats=Counter()
    for f in sorted(rem,key=lambda f:(len(rem[f]),f)):
        for s in sorted(rem[f]):
            if time.monotonic()-start>=deadline: return stats
            solver.conf_budget(budget)
            ans=solver.solve_limited(assumptions=assumption(supports[f],s))
            stats[str(ans)]+=1
            if ans is False:
                rem[f].remove(s); anchorcut(f,s,add)
                if not rem[f]:
                    for g in orbit[f]: beyond(supports[g],add)
    return stats
print("Binary stage:",dict(query(1000,45)),"remaining",sum(map(len,rem.values())),flush=True)

# Full ternary count for all 3^21 integral, common-boundary translations.
# Compare the arithmetic recurrence on fixed slack assignments with direct
# subset enumeration on a smaller footprint before using its full output.
def direct_test():
    from random import Random
    rng=Random(91); vs=[(0,-1,1) if i in (0,1,2,6,7,11) else (0,) for i in range(21)]
    x=np.array(list(product(*vs)),dtype=int)
    debt=np.maximum(0,-x@RI.T)
    for _ in range(12):
        z=np.array([rng.randrange(4) for _ in range(84)])
        expected=min(4,int(np.sum(np.all(debt<=z,axis=1))))
        factors=[]
        for i,sc in enumerate(scopes):
            factors.append((sc,{a:int(sum(RI[i,j]*v for j,v in zip(sc,a))>=-z[i])
                                for a in product(*[vs[j] for j in sc])}))
        for u in order:
            gr=[t for t in factors if u in t[0]]
            factors=[t for t in factors if u not in t[0]]
            sc=tuple(sorted({i for g,_ in gr for i in g}-{u})); arr={}
            for key in product(*[vs[j] for j in sc]):
                env=dict(zip(sc,key)); t=0
                for d in vs[u]:
                    env[u]=d; p=1
                    for g,ar in gr: p*=ar[tuple(env[j] for j in g)]
                    t+=p
                arr[key]=min(t,4)
            factors.append((sc,arr))
        assert min(4,np.prod([ar[()] for _,ar in factors]))==expected
direct_test()
# Keep the ternary circuit tractable if the triangulated graph is wider
# than expected: overlapping full-row footprints still project exactly
# the set of all distinct translates for their stated alphabets.
if work<=85000:
    modes=[[(0,-1,1)]*21]
else:
    modes=[[(0,-1,1) if fn(i,j)<=4 else (0,) for i,j in inn] for fn in
           (lambda i,j:i,lambda i,j:j,lambda i,j:8-i-j)]
for mode in modes:
    if not any(rem.values()) or time.monotonic()-start>190: break
    root=build(mode,4); add([-root])
    print("Signed count compiled:",sum(len(v)==3 for v in mode),"ternary vertices;",
          top,"variables",len(gatecache),"gates, elapsed",round(time.monotonic()-start,1),flush=True)
for budget in (1200,4000,10000,30000,80000,200000):
    if not any(rem.values()) or time.monotonic()-start>263: break
    stats=query(budget,263)
    print("Budget",budget,"results",dict(stats),"remaining",sum(map(len,rem.values())),
          "elapsed",round(time.monotonic()-start,1),flush=True)
print("Remaining maximizing-anchor defects:",{bytes(f).hex():sorted(s) for f,s in sorted(rem.items()) if s})
```

