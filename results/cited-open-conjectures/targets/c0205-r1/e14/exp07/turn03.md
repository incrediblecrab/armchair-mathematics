```python
from itertools import combinations
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
from threading import Timer
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver

start = monotonic()
V = range(21)
ALL = (1 << 21) - 1
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
def v(i,j): return 7*(i%3)+j

core = [10,73,56,3,97,22,52]
X = {v(i,j) for i in range(3) for j in (2,4,5,6)}
Y = set(V)-X
base = {(v(i,j),v(i,k)) for i in range(3) for j in range(7) for k in bits(core[j])}
I0 = {(x,y) for x,y in base if x in X and y in Y}
H0 = {(y,x) for y,x in base if y in Y and x in X}
fixed = base-I0-H0
groups = [[[(v(i,y),v(i+d,x)) for x in ports] for y in (0,1,3)]
          for i in range(3) for d,ports in [(1,(2,4,6)),(-1,(2,5,6))]]
H0all = H0 | {e for g in groups for row in g for e in row}
trades = [(i,h,(x,w),(u,y)) for i in sorted(I0) for h in sorted(H0all)
          for x,y in [i] for u,w in [h]
          if x!=w and u!=y and (x,w) not in base and (u,y) not in base]
E = sorted(I0 | H0all | {e for tr in trades for e in tr[2:]})
A = {e:i+1 for i,e in enumerate(E)}
N = len(E)
H = {A[e] for e in H0all}
I = sorted(A[e] for e in I0)
assert (len(I),len(H),len(trades),N) == (9,57,234,183)
pool = IDPool(start_from=N+1)
F = []
def amo(lits):
    if len(lits)<=5: return [[-a,-b] for a,b in combinations(lits,2)]
    return CardEnc.atmost(lits,1,vpool=pool,encoding=EncType.seqcounter).clauses
def one(lits):
    F.append(lits)
    F.extend(amo(lits))
orig = {e:pool.id() for e in sorted(H0all-H0)}
for g in groups:
    for row in [*g,*zip(*g)]: one([orig[e] for e in row])
uses = defaultdict(list)
for tr in trades:
    z=pool.id()
    for e in tr: uses[e].append(z)
for e in E:
    vs=uses[e]
    if e in I0 or e in H0: one([A[e],*vs])
    elif e in orig:
        opts=[A[e],*vs]
        F.extend(amo(opts))
        F.extend([-z,orig[e]] for z in opts)
        F.append([-orig[e],*opts])
    else:
        F.extend(amo(vs))
        F.extend([-z,A[e]] for z in vs)
        F.append([-A[e],*vs])
F.extend(CardEnc.atleast(I,3,vpool=pool,encoding=EncType.seqcounter).clauses)
F.extend(CardEnc.atmost(I,6,vpool=pool,encoding=EncType.seqcounter).clauses)

# Generate all directed cuts with no fixed crossing. Closure is enforced
# separately in each 7-vertex copy, since all fixed arcs are intracopy.
fixedrow=[sum(1<<j for u,j in fixed if i==u) for i in range(7)]
@lru_cache(None)
def closed(alive):
    return [m for m in range(128) if not m&~alive and
            all(not fixedrow[i]&(alive^m) for i in bits(m))]
er=[[(w,1<<(A[u,w]-1)) for u,w in E if u==i] for i in V]
@lru_cache(None)
def cross(u,R): return sum(b for w,b in er[u] if R>>w&1)
cs=set()
placements=0
for s,t in combinations(V,2):
    alive=ALL^(1<<s)^(1<<t)
    aa,bb,cc=[closed((alive>>(7*j))&127) for j in range(3)]
    for a in aa:
        for b in bb:
            ab=a|(b<<7)
            for c in cc:
                L=ab|(c<<14)
                R=alive^L
                if not L or not R: continue
                C=0
                for u in bits(L): C |= cross(u,R)
                cs.add(C)
                placements+=1
cross.cache_clear()
mins=[]
for C in sorted(cs,key=lambda m:(m.bit_count(),m)):
    if not any((B&C)==B for B in mins): mins.append(C)
cuts=[tuple(i+1 for i in bits(C)) for C in mins]
assert (placements,len(cs),len(cuts))==(14988,12274,5265)
F.extend(map(list,cuts))
rot={a:A[((u+7)%21,(w+7)%21)] for (u,w),a in A.items()}
def rotate(C): return tuple(sorted(rot[a] for a in C))
reps=[C for C in cuts if C==min(C,rotate(C),rotate(rotate(C)))]
assert {rotate(C) for C in cuts}==set(cuts)
inc=[0]*(N+1)
for j,C in enumerate(cuts):
    for a in C: inc[a] |= 1<<j

def cycle(P):
    adj=[[] for _ in V]
    for a in sorted(H&P):
        u,w=E[a-1]
        stack=[(u,-1,[a])]
        while stack:
            i,f,path=stack.pop()
            if i==w: return path
            stack.extend((j,i,path+[b]) for j,b in adj[i] if j!=f)
        adj[u].append((w,a)); adj[w].append((u,a))
    return []
best={}
def record(P):
    hit=multi=0
    for a in P:
        multi |= hit & inc[a]
        hit |= inc[a]
    assert hit.bit_count()==len(cuts)
    r=9-len(P.intersection(I))
    crit=sorted(a for a in H&P if inc[a]&~multi)
    if r not in best or len(crit)>best[r][0]:
        rows=[0]*21
        for u,w in [*fixed,*(E[a-1] for a in P)]: rows[u]|=1<<w
        best[r]=(len(crit),len(H&P),rows,[E[a-1] for a in crit])
def model(s): return {a for a in s.get_model() if 1<=a<=N}

# Classify feasible private cuts; no forest filter here, so UNSAT
# exclusions are valid even before applying the heavy-forest theorem.
Qmap={}
calls=0
stop=start+165
with Solver(name="g4",bootstrap_with=F) as s:
    timer=Timer(max(.01,stop-monotonic()),s.interrupt)
    timer.start()
    try:
        for C in reps:
            if monotonic()>=stop: break
            U=sorted(H.intersection(C))
            g=pool.id()
            if len(U)>1:
                s.append_formula([[-g,*c] for c in amo(U)])
            ass=[g,*(-a for a in C if a not in H)]
            Q=[]
            done=True
            while len(Q)<len(U):
                if monotonic()>=stop:
                    done=False
                    break
                ok=s.solve_limited(assumptions=ass,expect_interrupt=True)
                calls+=1
                if ok is None:
                    done=False
                    break
                if not ok: break
                P=model(s)
                a,=P.intersection(C)
                assert a in U and a not in Q
                Q.append(a); ass.append(-a)
                if not cycle(P): record(P)
            if not done: break
            s.add_clause([-g])
            for _ in range(3):
                if C in Qmap: assert Qmap[C]==tuple(sorted(Q))
                Qmap[C]=tuple(sorted(Q))
                C=rotate(C)
                Q=[rot[a] for a in Q]
    finally:
        timer.cancel(); timer.join(); s.clear_interrupt()
print("classified labelled cuts",len(Qmap),"/",len(cuts),"calls",calls,
      "private-heavy multiplicities",sorted(Counter(map(len,Qmap.values())).items()),
      "seconds",round(monotonic()-start,2),flush=True)

# For unclassified cuts, retain every heavy option (no unsound exclusion).
# A score flag needs a present heavy arc and a cut on which it is the sole hit.
marks={a:pool.id() for a in sorted(H)}
cover=defaultdict(list)
for C in cuts:
    Q=Qmap.get(C,tuple(a for a in C if a in H))
    if not Q: continue
    g=pool.id()
    for a in Q: cover[a].append(g)
    F.extend([-g,-a] for a in C if a not in Q)
    F.extend([-g,*c] for c in amo(list(Q)))
for a,b in marks.items():
    F.append([-b,a]); F.append([-b,*cover[a]])
rg={}
for r in range(3,7):
    g=rg[r]=pool.id()
    enc=CardEnc.equals(I,9-r,vpool=pool,encoding=EncType.seqcounter)
    F.extend([-g,*c] for c in enc.clauses)
with ITotalizer(lits=[-b for b in marks.values()],ubound=len(marks)-1,top_id=pool.top) as tot:
    F.extend(tot.cnf.clauses)
    rhs=list(tot.rhs)
def timed(s,ass,sec):
    timer=Timer(sec,s.interrupt); timer.start()
    try: return s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        timer.cancel(); timer.join(); s.clear_interrupt()

upper={r:21-r for r in rg}
def query(s,r,target,sec):
    end=monotonic()+sec
    while monotonic()<end:
        ass=[rg[r]]+([-rhs[len(marks)-target]] if target else [])
        ok=timed(s,ass,max(.01,end-monotonic()))
        if ok is not True: return ok
        P=model(s)
        cyc=cycle(P)
        if cyc: s.add_clause([-a for a in cyc]); continue
        record(P)
        assert best[r][0]>=target
        return True
    return None

with Solver(name="g4",bootstrap_with=F) as s:
    for r in rg:
        if r not in best: query(s,r,0,3)
    tried=Counter()
    while monotonic()<start+275:
        jobs=[]
        for r in rg:
            lo=best.get(r,(-1,))[0]
            if lo>=upper[r]: continue
            mid=(max(0,lo)+upper[r]+1)//2
            jobs.append((tried[r,mid],r,mid))
        if not jobs: break
        k,r,target=min(jobs)
        allowance=min(3*(2**min(k,4)),start+275-monotonic())
        if allowance<=.05: break
        ok=query(s,r,target,allowance)
        tried[r,target]+=1
        if ok is False: upper[r]=target-1
        print("r,target,result,lower,upper",r,target,ok,best.get(r,(-1,))[0],
              upper[r],flush=True)

# Independent definition-level verification for each retained best graph.
def reach(rows,u,alive):
    seen=front=1<<u
    while front:
        m=0
        for i in bits(front): m|=rows[i]
        front=m&alive&~seen
        seen|=front
    return seen
for r,(score,h,rows,crit) in sorted(best.items()):
    rev=[sum(1<<i for i in V if rows[i]>>j&1) for j in V]
    assert {i for i in V if rows[i].bit_count()==3}==X
    assert {i for i in V if rev[i].bit_count()==3}==Y
    checks=0
    for k in range(3):
        for S in combinations(V,k):
            alive=ALL^sum(1<<i for i in S)
            u=next(bits(alive))
            assert reach(rows,u,alive)==reach(rev,u,alive)==alive
            checks+=1
    wits={}
    for u,w in sorted(H0all):
        if not rows[u]>>w&1: continue
        tmp=rows.copy(); tmp[u]^=1<<w
        for s,t in combinations(sorted(set(V)-{u,w}),2):
            alive=ALL^(1<<s)^(1<<t)
            if not reach(tmp,u,alive)>>w&1:
                wits[u,w]=(s,t)
                break
    assert set(crit)==set(wits) and checks==232 and h==21-r
    print("trades",r,"critical bounds",[score,upper[r]],"of",h,
          "checks",checks,"rows",rows,"separators",wits,flush=True)
```
