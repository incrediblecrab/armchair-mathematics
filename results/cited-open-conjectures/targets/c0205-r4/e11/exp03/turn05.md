```python
from itertools import combinations
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.card import CardEnc, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

# In the free tier, is the checked lower bound of six dispensable arcs tight?
# Charge the six already proved compulsory and dispensable separately.
V = tuple(range(15))
L,R,T = V[:6],V[6:12],V[12:]
a,b,z = T
P,Q = {0,1,2,6,7,8,a},{3,4,5,9,10,11,b}
six = {(z,i) for i in (0,1,2)} | {(i,z) for i in (9,10,11)}
A = (1<<15)-1
seps = [sum(1<<i for i in s) for k in range(3) for s in combinations(V,k)]
ids = IDPool()
new = ids.id
cs = []
E = {(u,v):new() for u in V for v in V if u!=v and
     not ((u in L and v in R) or (u in R and v in L))}
def am(xs,k):
    if k<len(xs): cs.extend(CardEnc.atmost(xs,k,vpool=ids).clauses)
def al(xs,k):
    cs.extend(CardEnc.atleast(xs,k,vpool=ids).clauses)
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t
def reach(rows,m,u):
    seen = todo = 1<<u
    while todo:
        t = todo & -todo
        todo ^= t
        d = rows[t.bit_length()-1] & m & ~seen
        todo |= d
        seen |= d
    return seen

for i in V:
    for ls,low in (([x for (u,v),x in E.items() if u==i],i in P),
                   ([x for (u,v),x in E.items() if v==i],i in Q)):
        al(ls,3 if low else 4)
        if low: am(ls,3)
for es,choices in (([(u,v) for u in (3,4,5,b) for v in (0,1,2)],[(3,0),(b,0)]),
                   ([(u,v) for u in (9,10,11) for v in (6,7,8,a)],[(9,6),(9,a)])):
    am([E[e] for e in es],1)
    cs.append([E[e] for e in choices])

cuts = set()
def cut(x,y):
    c = tuple(sorted(E[i,j] for i in x for j in y if (i,j) in E))
    if c not in cuts: cuts.add(c); cs.append(list(c))
for bag in (L,R):
    for k in range(1,7):
        for xx in combinations(bag,k):
            x = set(xx)
            rest = (set(bag)|set(T))-x
            for ss in combinations(sorted(rest),2):
                y = rest-set(ss)
                cut(x,y); cut(y,x)
    for t in T:
        # After deleting the other terminals, t must enter and leave this bag.
        cut([t],bag); cut(bag,[t])

miss = {}
for (u,v),e in E.items():
    if u in P or v in Q or (u,v) in six: continue
    bad = miss[u,v] = new()
    cs.append([-bad,e])
    X,Y,S = ([new() for i in V] for j in range(3))
    g = [-e,bad]
    cs.append(g+[X[u]]); cs.append(g+[Y[v]])
    for i in V:
        cs.append(g+[X[i],Y[i],S[i]])
        cs.extend([[-X[i],-Y[i]],[-X[i],-S[i]],[-Y[i],-S[i]]])
    am(S,2)
    for (i,j),f in E.items():
        if (i,j)!=(u,v): cs.append([-X[i],-Y[j],-f])

total = ITotalizer(lits=list(miss.values()),ubound=len(miss),top_id=ids.top)
cs.extend(total.cnf.clauses)
# Pay no symmetry cost for permuting untouched non-distinguished vertices:
# lexicographic canonicalization is unnecessary for correctness, so omit it.
print("free tier, non-fan potential heavy arcs",len(miss),
      "vars",total.top_id,"base clauses",len(cs),flush=True)

def audit(rows):
    assert all(not (rows[u]>>u&1) for u in V)
    rev = [sum(1<<u for u in V if rows[u]>>v&1) for v in V]
    deg = [(x.bit_count(),y.bit_count()) for x,y in zip(rows,rev)]
    assert {u for u in V if deg[u][0]==3}==P and {u for u in V if deg[u][1]==3}==Q
    assert min(min(d) for d in deg)>=3
    assert sum(rows[u]>>v&1 for u in (3,4,5,b) for v in (0,1,2))==1
    assert sum(rows[u]>>v&1 for u in (9,10,11) for v in (6,7,8,a))==1
    for s in seps:
        m = A^s
        u = next(bits(m))
        assert reach(rows,m,u)==reach(rev,m,u)==m
    absent = []
    for u in V:
        for v in bits(rows[u]):
            rows[u] ^= 1<<v
            if all(reach(rows,A^s,u)>>v&1 for s in seps if not s & ((1<<u)|(1<<v))):
                absent.append((u,v))
            rows[u] ^= 1<<v
    assert six<=set(absent)
    return sum(x for x,y in deg),absent

def limit(s,ass,t):
    tm = Timer(max(.05,t),s.interrupt)
    tm.start()
    try: return s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally: tm.cancel(); tm.join(); s.clear_interrupt()

# A verified feasible starting point from the previous degree-only search.
best = [16390,13,4099,20528,20520,28688,20608,2368,1216,23552,27136,26112,262,977,495]
ar,disp = audit(best)
lo,hi = 0,len(disp)-6
print("starting bound including six",6+lo,6+hi,flush=True)
start = monotonic()
with Solver(name="g4",bootstrap_with=cs) as sol:
    unknown = set()
    while lo<hi and monotonic()-start<198:
        options = [d for d in range(lo,hi) if d not in unknown]
        if not options: break
        # Include the exact lower-bound test before bisection.
        d = lo if not unknown and lo==0 else min(options,key=lambda j:abs(j-(hi+lo-1)/2))
        t = min(40,197-(monotonic()-start))
        end = monotonic()+t
        while monotonic()<end:
            ok = limit(sol,[-total.rhs[d]],end-monotonic())
            if ok is not True: break
            pos = {x for x in sol.get_model() if x>0}
            rows = [sum(1<<v for v in V if E.get((u,v)) in pos) for u in V]
            rev = [sum(1<<u for u in V if rows[u]>>v&1) for v in V]
            before = len(cs)
            for s in seps:
                m = A^s
                r = next(bits(m))
                for rr,back in ((rows,False),(rev,True)):
                    x = reach(rr,m,r)
                    if x!=m:
                        xx,yy = tuple(bits(x)),tuple(bits(m^x))
                        cut(yy,xx) if back else cut(xx,yy)
            if len(cs)==before:
                ar,disp = audit(rows)
                assert len(disp)<=6+d
                best = rows; hi = len(disp)-6
                print("attainer: deletions 121/121; arcs",ar,"dispensable",disp,
                      "masks",best,flush=True)
                break
            for c in cs[before:]: sol.add_clause(c)
        else:
            ok = None
        if ok is False: lo = d+1
        if ok is None: unknown.add(d)
        print("budget for extra misses",d,"SAT?",ok,"minimum total in",
              (6+lo,6+hi),"elapsed",round(monotonic()-start,1),flush=True)

if lo:
    bound = -total.rhs[lo-1]
    formula = cs+[[bound]]
    with Solver(name="g4",bootstrap_with=formula,with_proof=True) as s:
        ok = limit(s,[],min(52,255-(monotonic()-start)))
        proof = (s.get_proof() or []) if ok is False else None
    if proof is not None:
        digest = sha256()
        steps = 0
        with Solver(name="m22",bootstrap_with=formula) as s:
            empty = False
            for line in proof:
                if line.startswith("d "): continue
                c = list(map(int,line.split()))
                assert c.pop()==0
                assert not s.propagate(assumptions=[-l for l in c])[0]
                s.add_clause(c)
                digest.update((" ".join(map(str,c+[0]))+"\n").encode())
                steps += 1
                if not c: empty = True; break
            if not empty:
                assert not s.propagate()[0]
                digest.update(b"0\n"); steps += 1
        print("certified minimum total >=",6+lo,"RUP additions",steps,
              "sha256",digest.hexdigest(),flush=True)
    else:
        print("independent lower bound proof run status",ok,flush=True)
print("final total dispensable interval",6+lo,6+hi,flush=True)
```
