```python
from itertools import combinations, combinations_with_replacement
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
from math import comb
from multiprocessing import get_context
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195, Minisat22

start = monotonic()
N = 38
V = range(N)
pairs = list(combinations(V,2))
E = [[0]*N for _ in V]
for i,(u,v) in enumerate(pairs,1):
    E[u][v] = E[v][u] = i
T = len(pairs)+1
rp = list(combinations(range(6),2))

def ap(B):
    p = B
    for t in range(4):
        if t%2:
            p = [b & ((1<<(x.bit_length()-1))-1) if x else 0 for b,x in zip(B,p)]
        else:
            q = []
            seen = 0
            for b,x in zip(B,p):
                q.append(b&seen)
                seen |= x
            p = q
    return any(p)

# Rebuild the local projections independently in this run.
W = defaultdict(set)
D2 = defaultdict(set)
for low in combinations(range(10),5):
    w = tuple(int(i not in low) for i in range(10))
    if any(2*sum(w[:i])>i for i in range(11)): continue
    for cut in range(11):
        h,k = cut-sum(w[:cut]),sum(w[:cut])
        seq = list(range(cut,10))+list(range(cut))
        if any(all(w[min(x,y)]>=w[max(x,y)] for x,y in
                   ((a,f),(f,b),(b,e),(e,c),(c,d)))
               for a,b,c,d,e,f in combinations(seq,6)): continue
        W[h,k].add(w)
        for g in range(11):
            for pre in (0,1):
                if not (g<=cut if pre else g>=cut): continue
                cyc = [-2]+list(range(g))+[-1]+list(range(g,10))
                c = 1+cut+pre
                seq2 = cyc[c:]+cyc[:c]
                for early in (0,1):
                    B = [0]*12
                    for i,j in combinations(range(12),2):
                        x,y = sorted((seq2[i],seq2[j]))
                        if (y==-1 if x==-2 else (y<g)==bool(early) if x==-1 else w[x]>=w[y]):
                            B[i] |= 1<<j
                    if not ap(B):
                        D2[h,k,pre,early].add((g-sum(w[:g]),sum(w[:g])))

parts = [tuple(reversed(t)) for t in combinations_with_replacement(range(6),6)]
profiles = []
for H in parts:
    if any(not W[H[r],H[s]] for r,s in rp): continue
    m = sum(H)
    D = {}
    for pre in (0,1):
        for early in (0,1):
            D[pre,early] = {sum(P) for P in parts
                if all((p<=h if pre else p>=h) for p,h in zip(P,H))
                and all((P[r],P[s]) in D2[H[r],H[s],pre,early] for r,s in rp)}
    # Retain exact possible positions of each rank in the two-rank-word
    # relaxation. A rank is a blue 5-clique, not just five unrelated sites.
    pref = {}
    for r,s in rp:
        good = set()
        for w in W[H[r],H[s]]:
            code = 1
            for bit in w:
                code = 2*code+bit
                good.add(code)
        pref[r,s] = good
    codes = {k:1 for k in rp}
    pos = [[] for _ in range(6)]
    shapes = [set() for _ in range(6)]
    def dfs(i):
        if i==30:
            for r in range(6): shapes[r].add(tuple(pos[r]))
            return
        for r in range(6):
            if len(pos[r]) >= (H[r] if i<m else 5): continue
            keys = [(s,r) for s in range(r)]+[(r,s) for s in range(r+1,6)]
            upd = [2*codes[k]+int(r==k[1]) for k in keys]
            if not all(z in pref[k] for k,z in zip(keys,upd)): continue
            for k,z in zip(keys,upd): codes[k]=z
            pos[r].append(i); dfs(i+1); pos[r].pop()
            for k in keys: codes[k]//=2
    dfs(0)
    if all(shapes): profiles.append((H,D,shapes))
print("cut profiles",len(profiles),"max shapes for one rank",
      max(len(ss) for _,_,S in profiles for ss in S),"prep seconds",
      round(monotonic()-start,1),flush=True)

class CNF:
    def __init__(self):
        self.n=T; self.c=[[T]]
    def var(self):
        self.n+=1; return self.n
    def add(self,*l):
        if T not in l: self.c.append([x for x in l if x!=-T])
    def atmost(self,x,k):
        if len(x)<=k: return
        z=CardEnc.atmost(lits=x,bound=k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(z.nv,self.n);self.c.extend(z.clauses)

def thresholds(f,xs,cap):
    o=[T]+[-T]*cap
    for i,x in enumerate(xs,1):
        n=[T]+[-T]*cap
        for j in range(1,min(cap,i)+1):
            y=n[j]=f.var()
            f.add(-o[j],y); f.add(-o[j-1],-x,y)
            f.add(-y,o[j],o[j-1]); f.add(-y,o[j],x)
        o=n
    return o

f=CNF()
d8=[]; extra=[]
for a in V:
    ds=thresholds(f,[-E[a][v] for v in V if v!=a],10)
    f.add(ds[7]); d8.append(ds[8]); extra.extend(ds[8:])
f.atmost(extra,18)
f.atmost(d8,18)

@lru_cache(None)
def clique(q):
    if len(q)<2: return T
    z=f.var()
    for i,j in combinations(q,2): f.add(-z,-E[i][j])
    if len(q)==5:
        for x in V:
            if x in q: continue
            seq=sorted((*q,x))
            trav=[seq[i] for i in (0,5,1,4,2,3)]
            p=trav.index(x)
            nb=trav[max(0,p-1):p]+trav[p+1:p+2]
            f.add(-z,*[E[x][v] for v in nb])
    return z

@lru_cache(None)
def options(gs):
    if T in gs: return T
    if len(gs)==1: return gs[0]
    z=f.var(); f.add(-z,*gs)
    return z

# For a full vertex choose the cut profile and the number j of early-side
# blue neighbours. If the last possible early gap is L and the first late
# gap is U, red neighbours of ordinals L,...,U-1 occupy the actual cyclic
# sites j+L,...,j+U-1. Thus every corresponding clique SHAPE must survive
# jointly, with all its edges blue. This applies to every full vertex.
for a in V:
    order=[(a+1+i)%N for i in range(37)]
    cut=37-a
    gates=[]
    for H,D,S in profiles:
        m=sum(H); preholes=cut-m
        if not 0<=preholes<=7:continue
        for j in range(8):
            ep=min(j,preholes)
            ns={(1,1):ep,(0,1):j-ep,(1,0):preholes-ep,(0,0):7-j-preholes+ep}
            if any(n and not D[key] for key,n in ns.items()):continue
            L=max((g for key,n in ns.items() if n and key[1] for g in D[key]),default=0)
            U=min((g for key,n in ns.items() if n and not key[1] for g in D[key]),default=30)
            assert L<=3 and U>=25
            z=f.var(); gates.append(z)
            for i in range(L,U): f.add(-z,E[a][order[i+j]])
            for shapes in S:
                gs=tuple(sorted({clique(tuple(sorted(order[t+j] for t in q if L<=t<U)))
                                 for q in shapes}))
                f.add(-z,options(gs))
    f.add(d8[a],*gates)
    for t,x in enumerate(order):
        if 10<=t<25: f.add(d8[a],E[a][x])
        else:
            near=order[:t] if t<10 else order[t+1:]
            for y in near: f.add(d8[a],E[a][x],-E[a][y],-E[x][y])

# Exact global exclusions, including all near-band cycles with every
# clockwise gap at least 4 (an acceleration, not a band assumption).
P={(i,j):E[i][j] for i,j in pairs}
for size in range(3,8):
    Q={}
    for i in range(N-7):
        for j in range(i+size-1,N-(8-size)):
            z=Q[i,j]=f.var()
            for h in range(i+size-2,j): f.add(-P[i,h],-E[h][j],z)
    P=Q
for (i,h),z in P.items():
    for j in range(h+1,N): f.add(-z,-E[h][j],-E[i][j])
nc=0
for q in combinations(range(N-3*7),8):
    v=[x+3*i for i,x in enumerate(q)]
    if N-v[-1]+v[0]>=4:
        f.add(*[-E[v[t-1]][v[t]] for t in range(8)])
        nc+=1
P={k:T for k in pairs}
for r in range(4):
    Q={}
    for v in V:
        seen=-T
        seq=([(u,v) for u in range(v)] if r%2==0 else [(v,u) for u in range(37,v,-1)])
        for i,j in seq:
            Q[i,j]=seen
            if P[i,j]!=-T:
                z=f.var(); f.add(-seen,z);f.add(-P[i,j],E[i][j],z);seen=z
    P=Q
for (i,j),z in P.items():f.add(-z,E[i][j])

def rank(c,a):
    order=[(a+1+i)%N for i in range(37)]
    g={v:[E[a][v]]+[c.var() for _ in range(5)]+[-T] for v in order}
    for v in order:
        for r in range(5):c.add(-g[v][r+1],g[v][r])
    for u,v in combinations(order,2):
        for r in range(6): c.add(-E[u][v],-g[u][r],-g[v][0],g[v][r+1])
    for r in range(6):
        group=[]
        for v in order:
            z=c.var(); group.append(z)
            c.add(-z,g[v][r]);c.add(-z,-g[v][r+1]);c.add(z,-g[v][r],g[v][r+1])
        c.atmost(group,5)
    return g

def count(mask):
    R=[[False]*N for _ in V]
    for i,(u,v) in enumerate(pairs):R[u][v]=R[v][u]=bool(mask>>i&1)
    mc=0
    for a in V:
        d=[int(x>a and R[a][x]) for x in V]
        for _ in range(6):d=[sum(d[h] for h in range(a+1,x) if R[h][x]) for x in V]
        mc+=sum(d[x] for x in range(a+1,N) if R[a][x])
    return mc,sum(not(R[a][f] or R[f][b] or R[b][e] or R[e][c] or R[c][d])
                  for a,b,c,d,e,f in combinations(V,6))

def worker(s):
    c=CNF(); c.n=f.n; c.c=f.c.copy()
    a,b=2*s,2*s+1
    for i in range(s):c.add(d8[2*i],d8[2*i+1])
    c.add(-d8[a]);c.add(-d8[b])
    A,B=rank(c,a),rank(c,b)
    seq=[(b+1+i)%N for i in range(36)]
    for x in seq:
        for r in range(6):c.add(-E[a][b],-B[x][r],-A[x][0],A[x][r+1])
    for u,v in combinations(seq,2):
        for r in range(6):
            c.add(-E[a][b],-E[u][v],-B[u][r],-A[v][0],A[v][min(6,r+2)])
    t0=monotonic()
    with Cadical195(bootstrap_with=c.c,with_proof=True) as sol:
        sol.configure({"factor":0,"block":0,"condition":0})
        if sol.solve():
            ps={x for x in sol.get_model() if x>0}
            mask=sum(1<<j for j in range(len(pairs)) if j+1 in ps)
            chk=count(mask)
            print("independent counts",chk,"of",comb(N,8),comb(N,6),flush=True)
            assert chk==(0,0)
            print("VERIFIED red mask",format(mask,"x"),flush=True)
            return
        proof=sol.get_proof()
        print("solver UNSAT",s+1,"conflicts",sol.accum_stats()["conflicts"],
              "trace lines",len(proof),"seconds",round(monotonic()-t0,2),flush=True)
    # Independent RUP replay. Ignoring deletion lines is sound for RUP.
    # Finally demand a unit-propagation contradiction in the checked DB.
    n=0; digest=sha256()
    with Minisat22(bootstrap_with=c.c) as check:
        for line in proof:
            if line.startswith("d"): continue
            cl=list(map(int,line.split()))
            assert cl.pop()==0
            ok,_=check.propagate(assumptions=[-x for x in cl])
            if ok:
                print("not RUP at addition",n+1,"length",len(cl),
                      "(branch not certified)",flush=True)
                return
            check.add_clause(cl)
            digest.update((line+"\n").encode())
            n+=1
            if not cl:break
        assert not check.propagate()[0],"missing final contradiction"
    print("CHECKED",s+1,"RUP additions",n,"sha256",digest.hexdigest(),
          "total seconds",round(monotonic()-t0,2),flush=True)

print("global CNF",f.n,len(f.c),"short-gap cycles",nc,"time",round(monotonic()-start,1),flush=True)
ctx=get_context("fork")
for s in (9,0,18,8,10,7,11,6,12,5,13,4,14,3,15,2,16,1,17):
    left=285-(monotonic()-start)
    if left<5:break
    p=ctx.Process(target=worker,args=(s,));p.start();p.join(min(57,left))
    if p.is_alive():
        p.terminate();p.join()
        print("time limit, no checked conclusion",s+1,flush=True)
    elif p.exitcode:raise RuntimeError(("branch",s+1,p.exitcode))
```
