```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
import hashlib, time
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

start = time.monotonic()
V = [(i,j) for j in range(9) for i in range(9-j)]
ix = {p:i for i,p in enumerate(V)}
inn = [p for p in V if min(*p,8-sum(p))>0]
idx = {p:i for i,p in enumerate(inn)}
edges = defaultdict(list)
def tri(a,b,c):
    for p,q,t in ((a,b,c),(b,c,a),(c,a,b)):
        edges[tuple(sorted((ix[p],ix[q])))].append(ix[t])
for i,j in V:
    if i+j<8: tri((i,j),(i+1,j),(i,j+1))
    if i+j<7: tri((i+1,j),(i,j+1),(i+1,j+1))
rh = [(*e,*t) for e,t in sorted(edges.items()) if len(t)==2]
R = np.zeros((84,45),dtype=np.int16)
for s,(a,b,c,d) in enumerate(rh): R[s,[a,b,c,d]]=[1,1,-1,-1]
RI = R[:,[ix[p] for p in inn]]
paths = [[(i,0) for i in range(9)],[(8-i,i) for i in range(9)],[(0,8-i) for i in range(9)]]
D = np.zeros((3,8,45),dtype=np.int16)
for k,path in enumerate(paths):
    for i,(p,q) in enumerate(zip(path,path[1:])): D[k,i,[ix[p],ix[q]]]=[-1,1]
bits = [[i for i in range(8) if m>>i&1] for m in range(256)]
rev = [int(f"{m:08b}"[::-1],2) for m in range(256)]
part = [tuple(reversed([p-t for t,p in enumerate(b)])) for b in bits]
def canon(f):
    return min(tuple(sorted(f)),tuple(sorted(255^rev[m] for m in f)),
               key=lambda v:(v[0].bit_count(),v))
@lru_cache(None)
def lr(a,b,c):
    if any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    tab={}; used=[0]*len(b)
    def go(t):
        if t==len(cells): return 1
        i,j=cells[t]; total=0
        for v in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(b)-1)+1):
            if used[v]==b[v] or (v and used[v]>=used[v-1]): continue
            used[v]+=1; tab[i,j]=v
            total+=go(t+1)
            used[v]-=1; del tab[i,j]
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
obj=np.random.default_rng(413).random(84)
supports={}; lookup={}
for f in sorted(F):
    h=sum(H1[s][m] for s,m in enumerate(f))
    x=linprog(obj,A_eq=R.T,b_eq=h,bounds=(0,1),method="highs").x
    S=tuple(np.flatnonzero(x>.5).tolist())
    assert len(S)==f[0].bit_count()*(8-f[0].bit_count()) and np.array_equal(R[list(S)].sum(axis=0),h)
    supports[f]=S; lookup[f]=canon(f)
old={'010180':[1,3,5,7,9], '010240':[17,20,23,26,29], '010420':[36,39,42,45],
     '010810':[52,55,58], '020220':[20,23,26,29,33], '020410':[39,42,45],
     '020808':[19,38,55,58,61,62], '040408':[22,42,45,48,50,62]}
rem={tuple(bytes.fromhex(f)):set(s) for f,s in old.items()}
rd={tuple(a):i for i,a in enumerate(R)}
syms=[]
for perm in permutations(range(3)):
    def tr(p):
        q=(*p,8-sum(p)); return (q[perm[0]],q[perm[1]])
    vp=[ix[tr(p)] for p in V]
    syms.append(np.array([rd[tuple(a[vp])] for a in R]))

# On a prescribed defect, project out the fixed slack thresholds first.
# Bounds are valid for untruncated heights: H=INF denotes no upper bound.
cap=3; INF=10**6
def th(i,k): return 1+int(i)+84*(int(k)-1)
pairs=defaultdict(list)
for i,j in combinations(range(84),2): pairs[tuple(R[i]+R[j])].append((i,j))
eqs=[(a,b) for g in pairs.values() for a,b in permutations(g,2)]
trip={}
for a,b,c in combinations(range(84),3):
    key=(R[a]+R[b]+R[c]).tobytes(); T=(a,b,c)
    for U in trip.get(key,()):
        if set(T).isdisjoint(U): eqs.extend(((T,U),(U,T)))
    trip.setdefault(key,[]).append(T)
del trip
eqarr=[]
for k in (2,3):
    a,b=zip(*[(a,b) for a,b in eqs if len(a)==k])
    eqarr.append((np.array(a),np.array(b)))
gapids=[[pairs[tuple(D[s,j]-D[s,j+1])][0] for j in range(7)] for s in range(3)]
FacGroups={}
for k in (7,12,15,16):
    fs=[f for f,S in supports.items() if len(S)==k]
    FacGroups[k]=np.array([supports[f] for f in fs]),fs

def bounds(f,s):
    L=np.zeros(84,dtype=int); H=np.full(84,INF,dtype=int)
    H[list(supports[f])]=0; L[s]=H[s]=1
    while True:
        l,h=L.copy(),H.copy()
        for S,fs in FacGroups.values():
            tgt=np.array([1 if lookup[g] in rem and rem[lookup[g]] else 2 for g in fs])
            v=H[S]
            np.maximum.at(L,S,(tgt-v.sum(axis=1))[:,None]+v)
        for A,B in eqarr:
            u=H[A].sum(axis=1); v=L[B].sum(axis=1)
            # sum(B) >= v, so A[i] >= v - sum of other A upper bounds.
            np.maximum.at(L,A,(v-u)[:,None]+H[A])
            # sum(A) <= u only when every A upper bound is finite.
            small=u<INF
            if np.any(small):
                np.minimum.at(H,B[small],(u[small]-v[small])[:,None]+L[B[small]])
        if np.any(L>H): return None
        if np.array_equal(l,L) and np.array_equal(h,H): return L,H

# For unit coefficients the monotone CNF of sum(x)>=2 has |S| clauses.
# Store clauses as pairs of bitmasks, then specialize and drop subsumed
# clauses. This avoids burdening every chart with 120k unspecialized clauses.
def posclauses(L,H):
    cset=set()
    for f,S in supports.items():
        tgt=1 if lookup[f] in rem and rem[lookup[f]] else 2
        residual=tgt-sum(int(L[i]) for i in S)
        if residual<=0: continue
        T=[i for i in S if H[i]>L[i]]
        if residual==1:
            cset.add(tuple(sorted(th(i,L[i]+1) for i in T)))
        else:
            assert residual==2 and all(L[i]==0 for i in S)
            if not T: cset.add(())
            for i in T:
                cset.add(tuple(sorted(th(j,1+(i==j)) for j in T if j!=i or H[j]>=2)))
    # Posting bitsets: a previous clause subsumes c if every one of its
    # literals is in c, allowing threshold 2 to imply threshold 1.
    keep=[]; bylit=[0]*(84*cap+1); allbits=0
    for c in sorted(cset,key=lambda c:(len(c),-sum(i>84 for i in c),c)):
        allowed=set(c)
        for u in c:
            if u<=84: allowed.add(u+84)
        if allbits:
            candidates=allbits
            # Use explicit enumeration for short clauses; for the rest
            # use indexed complements. Skipping subsumption is always safe.
            for lit,occ in enumerate(bylit):
                if occ and lit not in allowed:
                    candidates &= ~occ
                    if not candidates: break
            if candidates: continue
        b=1<<len(keep); keep.append(c); allbits|=b
        for v in c: bylit[v]|=b
    return keep

# Precompute exact bitsets testing each binary displacement against each
# rhombus constraint at slack 0 or 1. A fixed defect greatly shrinks the
# 2^21 universe before the cardinality constraint is constructed.
N=1<<21; ns=np.arange(N,dtype=np.uint32)
packed=[np.packbits((ns>>i)&1,bitorder="little") for i in range(21)]
zero=np.zeros_like(packed[0]); cols=[packed[idx[p]] if p in idx else zero for p in V]
good=np.empty((2,84,2,len(zero)),dtype=np.uint8)
for k,(a,b,c,d) in enumerate(rh):
    for sign,(i,j,h,l) in enumerate(((a,b,c,d),(c,d,a,b))):
        x,y,u,v=(cols[t] for t in (i,j,h,l))
        good[sign,k,0]=~((~(x|y)&(u|v))|(~(x&y)&u&v))
        good[sign,k,1]=~(~(x|y)&u&v)
def eligible(sign,H):
    w=np.full(len(zero),255,np.uint8); w[0]=254
    for i in np.flatnonzero(H<2): w &= good[sign,i,H[i]]
    return np.flatnonzero(np.unpackbits(w,bitorder="little"))
ids=np.array([[idx.get(V[t],21) for t in rr] for rr in rh]).T
shift=np.arange(21,dtype=np.uint32)[:,None]
def debts(ns,sign):
    X=np.zeros((22,len(ns)),np.int8); X[:21]=(ns.astype(np.uint32)>>shift)&1
    return np.maximum(0,(2*sign-1)*(X[ids[0]]+X[ids[1]]-X[ids[2]]-X[ids[3]]))
def ass(S,s): return [th(s,1),-th(s,2)]+[-th(i,1) for i in S if i!=s]

# Precompute the small local equality implications once.
eqclauses=[]
for A,B in eqs:
    maxsum=cap if len(A)==2 else 2
    for k in range(1,maxsum+1):
        for v in product(range(k+1),repeat=len(A)):
            if sum(v)!=k: continue
            for w in product(range(k),repeat=len(B)):
                if sum(w)==k-1:
                    eqclauses.append(tuple([-th(i,u) for i,u in zip(A,v) if u]+
                                           [th(i,u+1) for i,u in zip(B,w)]))
digest=hashlib.sha256(); stats=Counter()
def attempt(f,s,limit,budget):
    BH=bounds(f,s)
    if BH is None: return False,("bound contradiction",)
    L,H=BH; lo=np.minimum(L,cap)
    pos=posclauses(L,H)
    with Solver(name="minicard") as sol:
        top=84*cap
        def new():
            nonlocal top
            top+=1; return top
        truth=np.zeros(84*cap+1,dtype=np.int8)
        for i in range(84):
            for k in range(1,cap+1):
                u=th(i,k)
                truth[u]=1 if L[i]>=k else -1 if H[i]<k else 0
                if truth[u]: sol.add_clause([u*int(truth[u])])
                if k>1: sol.add_clause([-u,th(i,k-1)])
        def add(cl):
            out=[]
            for x in cl:
                v=(1 if x>0 else -1)*truth[abs(x)] if abs(x)<=84*cap else 0
                if v>0: return
                if not v: out.append(int(x))
            sol.add_clause(out)
        for c in pos: sol.add_clause(c)
        for c in eqclauses: add(c)
        for g,ev in rem.items():
            for u in set(supports[g])-ev:
                for pm in syms: add([-x for x in ass(pm[list(supports[g])],pm[u])])
        allcost=[]
        for side in gapids:
            gaps=[]
            for i,j in side:
                g=new(); gaps.append(g)
                add([-g,-th(i,1)]); add([-g,-th(j,1)]); add([g,th(i,1),th(j,1)])
            cs=[]
            for i,j in combinations(range(8),2):
                v=new(); cs.append(v)
                for g in gaps[i:j]: add([-v,g])
                add([v]+[-g for g in gaps[i:j]])
            sol.add_atmost(cs,9); allcost+=cs
        sol.add_atmost(allcost,13)
        counts=[]; downs=[]; upseen=set(); downseen=set()
        def install(need,sign,mid):
            key=tuple(th(i,need[i]) for i in np.flatnonzero(need>lo))
            if sign:
                if mid in downseen: return
                downseen.add(mid); v=new(); downs.append(v)
                sol.add_clause([v]+[-x for x in key])
            elif key not in upseen:
                upseen.add(key); sol.add_clause([-x for x in key])
        for sign in (0,1):
            v=eligible(sign,H); score=np.empty(len(v),np.int16)
            for off in range(0,len(v),2048):
                Z=debts(v[off:off+2048],sign)
                score[off:off+Z.shape[1]]=(Z*(Z>lo[:,None])).sum(axis=0)
            order=np.argsort(score,kind="stable")[:limit]
            take=v[order]
            for off in range(0,len(take),2048):
                us=take[off:off+2048]; Z=debts(us,sign)
                for j,u in enumerate(us): install(Z[:,j],sign,int(u))
            counts.append((len(v),len(take)))
        if len(downs)>2: sol.add_atmost(downs,2)
        for retry in range(5):
            sol.conf_budget(budget)
            ans=sol.solve_limited()
            if ans is not True: break
            model=set(sol.get_model())
            z=np.array([sum(th(i,k) in model for k in (1,2,3)) for i in range(84)])
            # Separate by a single improving translation or three distinct
            # descending translations. The latter is ONE short clause.
            changed=False
            for sign in (0,1):
                v=eligible(sign,z)
                if len(v)<(3 if sign else 1): continue
                take=v[:96]; Z=debts(take,sign)
                w=np.argsort((Z*(Z>lo[:,None])).sum(axis=0),kind="stable")
                if not sign:
                    for j in w[:24]: install(Z[:,j],0,int(take[j]))
                else:
                    for j in range(min(25,len(w)-2)):
                        t=w[j:j+3]; need=Z[:,t].max(axis=1)
                        assert len(set(map(int,take[t])))==3
                        add([-th(i,need[i]) for i in np.flatnonzero(need)])
                changed=True
            if not changed: break
        return ans,(len(pos),counts,sol.accum_stats()["conflicts"])
print("Specialized integer-chart solver ready in",round(time.monotonic()-start,1),"s",flush=True)
closed=[]; details=[]
for epoch,(limit,budget) in enumerate(((1800,8000),(6500,24000),(16000,60000)),1):
    for j in range(7):
        for f in sorted(rem,key=lambda f:(len(old[bytes(f).hex()]),f)):
            if time.monotonic()-start>264: break
            u=old[bytes(f).hex()]
            if j>=len(u) or u[j] not in rem[f]: continue
            s=u[j]
            ans,meta=attempt(f,s,limit,budget)
            stats[str(ans)]+=1
            if ans is False:
                rem[f].remove(s); closed.append((bytes(f).hex(),s))
                digest.update(repr((f,s,meta)).encode())
            if len(details)<4: details.append((bytes(f).hex(),s,str(ans),meta))
        if time.monotonic()-start>264: break
    print("Epoch",epoch,"closed",len(closed),"by result",dict(stats),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if not any(rem.values()) or time.monotonic()-start>264: break
print("First chart diagnostics (positive clauses, eligible/installed displacements, conflicts):",details)
print("Closed now:",closed,"remaining:",{bytes(f).hex():sorted(s) for f,s in sorted(rem.items()) if s})
print("Replay digest:",digest.hexdigest())
```
