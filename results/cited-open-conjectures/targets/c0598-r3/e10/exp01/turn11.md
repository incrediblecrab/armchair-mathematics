```python
from itertools import combinations, permutations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Resolve the 49 remaining cores for (3,5), cap 7, three singleton
# blocks. A single incremental solver retains valid P6 cuts across cores.
cores = [181,318,378,689,753,967,976,1721,1785,1880,4474,5753,5817,5881,
         5976,6250,6522,6689,6698,6702,6762,7034,7721,7751,7752,13089,
         13114,13118,13178,13538,13561,13565,13571,13579,13592,13596,
         13690,14073,14147,14168,14265,28778,29290,29483,29498,29502,
         29520,29562,29648]
start=monotonic()
N=24; A=range(3); B=range(9,14); O=tuple(range(3,9))+tuple(range(14,24))
# 3..5 are designated private A reps, 6..8 are their extra occurrences.
# 14..18 are the private B reps; 19..23 miss A and must see B.
V={ij:k+1 for k,ij in enumerate(combinations(range(N),2))}
def E(i,j): return V[min(i,j),max(i,j)]
nv=len(V); C=[]; fixed={}
def new():
    global nv
    nv+=1
    return nv
def add(ls):
    c=[]
    for z in ls:
        if abs(z) in fixed:
            if fixed[abs(z)]==(z>0): return
        else: c.append(z)
    C.append(c)
for i,j in combinations(A,2): fixed[E(i,j)]=False
for a,b in product(A,B): fixed[E(a,b)]=True
for a,s in product(A,O): fixed[E(a,s)]=3<=s<9 and s%3==a
for b in B:
    for s in (*range(3,6),*range(14,19)): fixed[E(b,s)]=s==b+5
C.extend([v if t else -v] for v,t in fixed.items())
for s in range(19,24): add([E(b,s) for b in B])
for i in range(N):
    es=[E(i,j) for j in range(N) if i!=j]
    k=7-sum(fixed.get(v,False) for v in es)
    free=[v for v in es if v not in fixed]
    if k<len(free):
        card=CardEnc.atmost(free,k,top_id=nv,encoding=EncType.seqcounter)
        nv=card.nv; C.extend(card.clauses)
def lex(cols):
    pref=[]
    for x,y in cols:
        add(pref+[-x,y])
        u=new(); add(pref+[x,y,u]); add(pref+[-x,-y,u]); pref=[-u]
for b in range(9,13):
    lex([(E(b,s),E(b+1,s)) for s in range(6,9)]+
        [(E(b+5,s),E(b+6,s)) for s in range(3,9)]+
        [(E(b,s),E(b+1,s)) for s in range(19,24)])
# Sort leftover columns by their six core-outside incidences only. This
# is compatible with sorting B rows: the first six bits don't move.
for s in range(19,23): lex([(E(i,s),E(i,s+1)) for i in range(3,9)])

F=[0]*N; P=[0]*N
for (i,j),v in V.items():
    if fixed.get(v) is True: F[i]|=1<<j; F[j]|=1<<i
    if fixed.get(v) is not False: P[i]|=1<<j; P[j]|=1<<i
def bits(m):
    while m:
        t=m&-m; yield t.bit_length()-1; m-=t
ij6=list(combinations(range(6),2))
def cut(path):
    return tuple(sorted((1 if j-i>1 else -1)*E(path[i],path[j])
                 for i,j in ij6 if E(path[i],path[j]) not in fixed))
short=set()
def seed(path,can,cost,u):
    if len(path)==6:
        if path[0]<path[-1]: short.add(cut(path))
        return
    i=path[-1]
    for j in bits(can&(P[i] if cost<2 else F[i])):
        c=cost+int(not(F[i]>>j&1))
        v=u+int(not(F[i]>>j&1))+sum(E(k,j) not in fixed for k in path[:-1])
        if c==2 and v>6: continue
        seed(path+[j],can&~F[i]&~(1<<j),c,v)
for i in range(N): seed([i],((1<<N)-1)^(1<<i),0,0)
C.extend(short)

# Exact table: new vertex plus old five-set induces P6 for these traces.
bad={}
for pp in permutations(range(6)):
    if pp[0]>pp[-1]: continue
    es={tuple(sorted(e)) for e in zip(pp,pp[1:])}
    a=sum(1<<j for j,e in enumerate(combinations(range(5),2)) if e in es)
    b=sum(1<<i for i in range(5) if (i,5) in es)
    bad.setdefault(a,set()).add(b)
def forbid(g):
    L=[]
    for vs in combinations(range(len(g)),5):
        sig=sum(1<<k for k,(i,j) in enumerate(combinations(vs,2)) if g[i]>>j&1)
        if sig in bad:
            L.append((sum(1<<i for i in vs),
                      {sum(1<<vs[i] for i in bits(t)) for t in bad[sig]}))
    return L
def allowed(m,L): return not any((m&k) in ts for k,ts in L)
def extend(g,m):
    return [v|((1<<len(g)) if m>>i&1 else 0) for i,v in enumerate(g)]+[m]
def mismatch(xs,m): return [-x if m>>i&1 else x for i,x in enumerate(xs)]
sel={}
for mask in cores:
    sel[mask]=w=new()
    g=[x&511 for x in F[:9]]
    for k,(i,j) in enumerate(ij6):
        i+=3; j+=3
        v=E(i,j)
        C.append([-w,v if mask>>k&1 else -v])
        if mask>>k&1: g[i]|=1<<j; g[j]|=1<<i
    L=forbid(g)
    for t in range(8):
        m=7|(t<<6)
        H=forbid(extend(g,m)) if allowed(m,L) else None
        ts=[s for s in range(64) if H is not None and allowed((1<<9)|(s<<3),H)]
        for b in B:
            ls=[-w]+mismatch([E(b,j) for j in range(6,9)],t)
            if not ts: C.append(ls); continue
            xs=[E(b+5,j) for j in range(3,9)]
            if len(ts)<=24:
                vs=[]
                for s in ts:
                    z=new(); vs.append(z)
                    C.extend([[-z,-v] for v in mismatch(xs,s)])
                C.append(ls+vs)
            else:
                C.extend([ls+mismatch(xs,s) for s in range(64) if s not in ts])
    for s in range(64):
        if not allowed(s<<3,L):
            for r in range(19,24):
                C.append([-w]+mismatch([E(r,j) for j in range(3,9)],s))
C.append(list(sel.values()))

K={(h,r):new() for h in range(N) for r in O}
T={(h,r):new() for h in range(N) for r in O}
for h in range(N):
    C.append([K[h,r] for r in O])
    for r in O:
        add([-K[h,r]]+([] if h==r else [-E(h,r)]))
        replies={b:[] for b in B}
        for s in O:
            if s==r: w=K[h,s]
            else:
                w=new(); add([-w,K[h,s]]); add([-w,E(r,s)])
            for b in B:
                v=E(b,s)
                if fixed.get(v) is True: continue
                if v not in fixed:
                    z=new(); C.extend(([-z,w],[-z,-v]))
                else: z=w
                replies[b].append((s,z))
        for a,b in product(A,B):
            C.append([-T[h,r]]+[z for s,z in replies[b] if not fixed[E(a,s)]])
        for g in range(N):
            add([-K[g,r],T[h,r]]+([] if g==h else [-E(g,h)]))
print("formula",nv,len(C),"preloaded path clauses",len(short),flush=True)

def paths(adj):
    batch=set()
    def walk(path,can):
        if len(path)==6:
            if path[0]<path[-1]: batch.add(cut(path))
            return
        nbr=adj[path[-1]]
        for j in bits(can&nbr):
            walk(path+[j],can&~nbr)
            if len(batch)>=350: break
    for i in range(N):
        walk([i],((1<<N)-1)^(1<<i))
        if len(batch)>=350: break
    return batch
pending=cores[:]; visits=Counter(); excluded=[]; survivors=[]
with Solver(name='cadical195',bootstrap_with=C) as S:
    for slice_secs in (2,4,10,30):
        again=[]
        for mask in pending:
            stop=min(start+271,monotonic()+slice_secs)
            while monotonic()<stop:
                S.conf_budget(600)
                ok=S.solve_limited(assumptions=[sel[mask]])
                if ok is None: continue
                if not ok:
                    S.add_clause([-sel[mask]]); excluded.append(mask)
                    break
                pos={v for v in S.get_model() if v>0}
                adj=[0]*N
                for (i,j),v in V.items():
                    if v in pos: adj[i]|=1<<j; adj[j]|=1<<i
                visits[mask]+=1; batch=paths(adj)
                if not batch:
                    survivors.append((mask,adj))
                    print("P6-free restricted survivor ONLY",mask,adj,flush=True)
                    break
                for c in batch: S.add_clause(c)
            else: again.append(mask)
        pending=again
        print("pass",slice_secs,"excluded",len(excluded),"pending",pending,
              "models",sum(visits.values()),flush=True)
        if not pending or monotonic()>=start+271: break
print("unresolved",pending,"restricted survivors",len(survivors))
```
