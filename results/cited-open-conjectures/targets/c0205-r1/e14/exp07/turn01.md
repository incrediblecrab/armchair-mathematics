```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from pathlib import Path
import gzip, json, tempfile, time, threading
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = time.monotonic()
n = 21
V = range(n)
ALL = (1 << n) - 1
core = [10, 73, 56, 3, 97, 22, 52]
def c(i, j): return 7 * (i % 3) + j
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

X = {c(i,j) for i in range(3) for j in (2,4,5,6)}
Y = set(V) - X
base = {(c(i,u),c(i,v)) for i in range(3) for u in range(7) for v in bits(core[u])}
I = sorted((u,v) for u,v in base if u in X and v in Y)
H0 = {(u,v) for u,v in base if u in Y and v in X}
fixed = base - set(I) - H0
groups = []
for i in range(3):
    for d,ports in [(1,(2,4,6)),(-1,(2,5,6))]:
        groups.append([[ (c(i,u),c(i+d,v)) for v in ports] for u in (0,1,3)])
H = H0 | {e for g in groups for row in g for e in row}
trades = []
for x,y in I:
    for u,v in sorted(H):
        a,b = (x,v),(u,y)
        if x != v and u != y and a not in base and b not in base:
            trades.append(((x,y),(u,v),a,b))
E = sorted(set(I) | H | {e for t in trades for e in t[2:]})
idx = {e:i for i,e in enumerate(E)}
def mask(es): return sum(1 << idx[e] for e in es)
HM = mask(H)
assert len(I)==9 and len(H0)==3 and len(H)==57
assert len({u for u,v in I}) == len({v for u,v in I}) == 9
ports0 = {g[j][j] for g in groups for j in range(3)}
reference = base | ports0
outdeg = [sum(u==i for u,v in reference) for i in V]
indeg = [sum(v==i for u,v in reference) for i in V]
assert X=={i for i in V if outdeg[i]==3} and Y=={i for i in V if indeg[i]==3}

# For every pair S, enumerate exactly the sets L closed under the fixed arcs in D-S.
# Strong connectivity requires hitting every resulting nonempty proper cut.
fr = [sum(1<<v for u,v in fixed if u==i) for i in V]
er = [[(v,1<<idx[u,v]) for u,v in E if u==i] for i in V]
@lru_cache(None)
def crossrow(i,R): return sum(b for v,b in er[i] if R>>v&1)
cuts = set()
placements = 0
for s,t in combinations(V,2):
    alive = ALL ^ (1<<s) ^ (1<<t)
    succ = [(fr[i] | 1<<i) & alive if alive>>i&1 else 0 for i in V]
    for j in bits(alive):
        for i in bits(alive):
            if succ[i]>>j&1: succ[i] |= succ[j]
    pred = [sum(1<<i for i in bits(alive) if succ[i]>>j&1) for j in V]
    stack = [(0,0)]
    while stack:
        L,R = stack.pop()
        rest = alive & ~(L|R)
        if rest:
            i = (rest & -rest).bit_length()-1
            if not succ[i]&R: stack.append((L|succ[i],R))
            if not pred[i]&L: stack.append((L,R|pred[i]))
        elif L and R:
            C = 0
            for i in bits(L): C |= crossrow(i,R)
            cuts.add(C)
            placements += 1
crossrow.cache_clear()
# A private hit of a larger cut is also a private hit of any contained cut:
# the latter must be hit in a strongly 3-connected realization.
mins = []
for C in sorted(cuts,key=lambda m:(m.bit_count(),m)):
    if not any(B&C==B for B in mins): mins.append(C)
print("cuts: placements, distinct, inclusion-minimal:",placements,len(cuts),len(mins),flush=True)

pool = IDPool()
A = {e:pool.id(('a',e)) for e in E}
F = []
def amo(lits):
    lits=list(lits)
    if len(lits)>1:
        if len(lits)<=5: F.extend([-a,-b] for a,b in combinations(lits,2))
        else: F.extend(CardEnc.atmost(lits,1,vpool=pool,encoding=EncType.seqcounter).clauses)
def one(lits):
    lits=list(lits)
    F.append(lits)
    amo(lits)
original = {e:pool.id(('port',e)) for e in H-H0}
rowblocks, colblocks = [], []
for g in groups:
    for block in g:
        one(original[e] for e in block)
        rowblocks.append(mask(block))
    for block in zip(*g):
        one(original[e] for e in block)
        colblocks.append(mask(block))

use = defaultdict(list)
for j,tr in enumerate(trades):
    z=pool.id(('trade',j))
    for e in tr: use[e].append(z)
for e in E:
    vs=use[e]
    if e in I or e in H0:
        one([A[e],*vs])
    elif e in H:
        opts=[A[e],*vs]
        amo(opts)
        F.extend([original[e],-z] for z in opts)
        F.append([-original[e],*opts])
    else:
        amo(vs)
        F.append([-A[e],*vs])
        F.extend([-z,A[e]] for z in vs)
# Exactly 9-r interface arcs survive; these already form a matching.
il=[A[e] for e in I]
F.extend(CardEnc.atleast(il,3,vpool=pool,encoding=EncType.seqcounter).clauses)
F.extend(CardEnc.atmost(il,6,vpool=pool,encoding=EncType.seqcounter).clauses)

# Compute possible single-vertex adjacency patterns, allowing a relaxation of trade pairing.
# A private cut may be discarded if even one row or column has no compatible pattern.
stars=[]
for direction,degs,blocks in [(0,outdeg,rowblocks),(1,indeg,colblocks)]:
    for i in V:
        opts=[e for e in E if e[direction]==i]
        need=degs[i]-sum(e[direction]==i for e in fixed)
        pats=[]
        star=mask(opts)
        relevant=[B for B in blocks if B&star]
        for es in combinations(opts,need):
            p=mask(es)
            if all((p&B).bit_count()<=1 for B in relevant): pats.append(p)
        assert pats
        stars.append((star,pats))
        if opts:
            F.extend(CardEnc.equals([A[e] for e in opts],need,vpool=pool,
                                    encoding=EncType.seqcounter).clauses)
@lru_cache(None)
def local(j,m):
    zero=False
    single=0
    for p in stars[j][1]:
        a=p&m
        if not a: zero=True
        elif a&(a-1)==0: single |= a
    return zero,single
private=[]
for C in mins:
    F.append([A[E[i]] for i in bits(C)])
    eligible=C&HM
    for j,(star,_) in enumerate(stars):
        m=C&star
        if not m or not eligible: continue
        zero,single=local(j,m)
        eligible &= (~star|single) if zero else single
    if eligible: private.append((C,eligible))
local.cache_clear()
support=Counter(i for C,Q in private for i in bits(Q))
print("trade options, possible arcs, private cuts:",len(trades),len(E),len(private),
      "private-cut counts per heavy option:",sorted(Counter(support[idx[e]] for e in H).items()),flush=True)

def rows_of(model):
    pos=set(z for z in model if z>0)
    arcs=fixed|{e for e in E if A[e] in pos}
    return [sum(1<<v for u,v in arcs if u==i) for i in V]
def cycle(rows):
    parent=list(V)
    def root(u):
        while parent[u]!=u: u=parent[u]
        return u
    adj=[[] for _ in V]
    for u,v in sorted(H):
        if not rows[u]>>v&1: continue
        a,b=root(u),root(v)
        if a==b:
            todo=[(u,-1,[(u,v)])]
            while todo:
                p,f,path=todo.pop()
                if p==v: return path
                todo.extend((q,p,path+[e]) for q,e in adj[p] if q!=f)
        parent[a]=b
        adj[u].append((v,(u,v))); adj[v].append((u,(u,v)))
    return []
def reach(rows,root,alive):
    seen=front=1<<root
    while front:
        more=0
        for i in bits(front): more |= rows[i]
        front=more&alive&~seen
        seen |= front
    return seen
def verify(rows):
    assert [r.bit_count() for r in rows]==outdeg
    assert [sum(r>>v&1 for r in rows) for v in V]==indeg
    assert not any(rows[i]>>i&1 for i in V)
    rev=[sum(1<<i for i in V if rows[i]>>v&1) for v in V]
    checks=0
    for q in range(3):
        for S in combinations(V,q):
            alive=ALL^sum(1<<i for i in S)
            a=(alive&-alive).bit_length()-1
            assert reach(rows,a,alive)==reach(rev,a,alive)==alive
            checks+=1
    witnesses={}
    for u,v in sorted(H):
        if not rows[u]>>v&1: continue
        tmp=rows.copy(); tmp[u]^=1<<v
        for s,t in combinations(set(V)-{u,v},2):
            alive=ALL^(1<<s)^(1<<t)
            if not reach(tmp,u,alive)>>v&1:
                witnesses[f"{u}>{v}"]=[s,t]
                break
    return checks,len([1 for u,v in H if rows[u]>>v&1]),witnesses

base_len=len(F)
cover=defaultdict(list)
for j,(C,Q) in enumerate(private):
    g=pool.id(('private',j))
    for i in bits(C&~Q): F.append([-g,-A[E[i]]])
    # At most one eligible arc if g is used; cutting off ineligible arcs is not enough.
    opts=[A[E[i]] for i in bits(Q)]
    for i in bits(Q): cover[i].append(g)
    if len(opts)>1:
        am=CardEnc.atmost(opts,1,vpool=pool,encoding=EncType.seqcounter).clauses
        F.extend([-g,*cl] for cl in am)
for e in sorted(H): F.append([-A[e],*cover[idx[e]]])
p=Path(tempfile.mkdtemp(prefix="switch21_"))
with gzip.open(p/'problem.json.gz','wt') as f:
    json.dump(dict(E=E,A=[A[e] for e in E],I=I,H=sorted(H),fixed=sorted(fixed),
                   groups=groups,original=[[u,v,z] for (u,v),z in sorted(original.items())],
                   base_len=base_len,F=F),f,separators=(',',':'))
print("saved",str(p/'problem.json.gz'),"vars",pool.top,"clauses",base_len,len(F),
      "setup_seconds",round(time.monotonic()-start,2),flush=True)
def timed(solver,seconds):
    timer=threading.Timer(seconds,solver.interrupt)
    timer.start()
    try: return solver.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel(); timer.join(); solver.clear_interrupt()
def getforest(solver,seconds):
    stop=time.monotonic()+seconds
    collisions=0
    while time.monotonic()<stop:
        ok=timed(solver,max(.01,stop-time.monotonic()))
        if ok is not True: return ok,None,collisions
        rows=rows_of(solver.get_model())
        cyc=cycle(rows)
        if not cyc: return True,rows,collisions
        solver.add_clause([-A[e] for e in cyc]); collisions+=1
    return None,None,collisions
with Solver(name='g4',bootstrap_with=F[:base_len]) as solver:
    ok,rows,ncyc=getforest(solver,8)
    print("benchmark",ok,"cycle cuts",ncyc,flush=True)
    if ok: print("benchmark rows",rows,"verification",verify(rows),flush=True)
    solver.append_formula(F[base_len:])
    ok,rows,ncyc=getforest(solver,max(1,min(210,275-(time.monotonic()-start))))
    print("full private-cut solve",ok,"cycle cuts",ncyc,"stats",solver.accum_stats(),flush=True)
    if ok: print("candidate rows",rows,"verification",verify(rows),flush=True)
```
