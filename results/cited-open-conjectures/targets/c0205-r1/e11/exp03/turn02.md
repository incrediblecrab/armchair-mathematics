```python
from itertools import combinations
from hashlib import sha256
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
I = range(9)
V = set(range(18))
edges = [(0,1),(2,1),(3,1),(3,4),(5,6),(7,6),(7,8)]
rep = [(9+i,j) for i,j in edges]
heavy = rep + [(9+j,i) for i,j in edges]
deletions = [frozenset(s) for k in range(3) for s in combinations(range(18),k)]
assert len(deletions) == 172

def interface(b,d):
    return [(0,9+b),(b,9),(b,13),(4,9+b),(d,9+d)]

def reachable(arcs, s, root):
    seen = {root}
    while True:
        new = {v for u,v in arcs if u in seen and v not in s} - seen
        if not new:
            return seen
        seen.update(new)

def arcset(rows,b,d):
    return set(heavy + interface(b,d)) | {
        a for i,r in enumerate(rows) for j in I if r & (1<<j)
        for a in ((i,j),(9+j,9+i))}

def strong_count(arcs):
    rev = {(v,u) for u,v in arcs}
    return sum(all(reachable(a,s,min(V-s)) == V-s for a in (arcs,rev))
               for s in deletions)

def audit(rows,b,d):
    a = arcset(rows,b,d)
    assert len(a) == 63 and all(u != v for u,v in a)
    assert [(sum(u==x for u,v in a),sum(v==x for u,v in a)) for x in range(18)] == (
        [(3,4)]*9+[(4,3)]*9)
    assert strong_count(a) == 172
    witnesses = []
    for u,v in heavy:
        aa = a-{(u,v)}
        bad = [s for s in deletions if u not in s and v not in s and
               v not in reachable(aa,s,u)]
        witnesses.append((len(bad), sorted(bad[0]) if bad else None))
    return witnesses

example = [320,20,168,50,257,128,261,28,97]
print("Independent attainer audit: b=6 d=2, base passes=172,",
      "heavy (number of failing deletion sets, first separator) =",audit(example,5,1),
      flush=True)

def build(b,d):
    pool = IDPool()
    P = {(i,j):pool.id(('p',i,j)) for i in I for j in I if i!=j}
    fixed = set(heavy+interface(b,d))
    variable = [(a,t) for (i,j),t in P.items() for a in ((i,j),(9+j,9+i))]
    clauses = []
    def exact(lits,k):
        clauses.extend(list(c) for c in combinations(lits,len(lits)-k+1))
        clauses.extend([-v for v in c] for c in combinations(lits,k+1))
    for i in I:
        exact([P[i,j] for j in I if i!=j],3-sum(u==i for u,v in fixed))
        exact([P[j,i] for j in I if i!=j],4-sum(v==i for u,v in fixed))

    # Ordinary strong-connectivity clauses, independent of all witness variables:
    # every nonempty pure-X subset has at least three external neighbors each way.
    pure = set()
    for mask in range(1,512):
        A = {i for i in I if mask>>i & 1}
        B = set(I)-A
        for reverse in (False,True):
            fx = {(v,u) for u,v in fixed} if reverse else fixed
            outside = {v for u,v in fx if u in A and v not in A}
            assert not (outside & set(I))
            t = 3-len(outside)
            if t <= 0:
                continue
            for z in combinations(sorted(B),min(t-1,len(B))):
                pure.add(tuple(sorted(P[j,i] if reverse else P[i,j]
                                      for i in A for j in B-set(z))))
    clauses.extend(map(list,sorted(pure)))

    # No cut catalog, fragment lemma, or size test: encode the definition
    # directly, activating exactly two of seven independent partition witnesses.
    mark = [pool.id(('mark',h)) for h in range(7)]
    exact(mark,2)
    for h,((u,v),z) in enumerate(zip(rep,mark)):
        L,R,S = [[pool.id((h,c,x)) for x in range(18)] for c in 'LRS']
        for x in range(18):
            l,r,s = L[x],R[x],S[x]
            clauses += [[l,r,s],[-l,-r],[-l,-s],[-r,-s],[z,-l],[z,-s]]
        clauses += CardEnc.atmost(S,bound=2,vpool=pool,encoding=EncType.seqcounter).clauses
        clauses += [[-z,L[u]],[-z,R[v]]]
        clauses += [[-L[x],-R[y]] for x,y in sorted(fixed-{(u,v)})]
        clauses += [[-L[x],-R[y],-t] for (x,y),t in variable]
    return clauses,P,fixed,variable

def connectivity_clauses(a,variable,fixed):
    cuts = set()
    for s in deletions:
        alive = V-s
        root = min(alive)
        for back,arcs in ((False,a),(True,{(v,u) for u,v in a})):
            l = reachable(arcs,s,root)
            if l == alive:
                continue
            r = alive-l
            if back:
                l,r = r,l
            assert not any(u in l and v in r for u,v in a|fixed)
            cuts.add(tuple(sorted({t for (u,v),t in variable if u in l and v in r})))
    return cuts

def solve_until(s,deadline):
    while monotonic()<deadline:
        s.conf_budget(1800)
        res = s.solve_limited()
        if res is not None:
            return res
    return None

def check_rup(base,trace,deadline):
    n = 0
    with Minisat22() as ck:
        conflict = False
        for c in base:
            if not ck.add_clause(c,no_return=False):
                conflict = True
                break
        for line in list(trace)+['0']:
            if line.startswith('d'):
                continue
            if n%128==0 and monotonic()>deadline:
                return ('CHECK-LIMIT',n)
            c = [int(x) for x in line.split()]
            assert c.pop()==0
            if not conflict:
                ok,_ = ck.propagate(assumptions=[-x for x in c])
                if ok:
                    return ('NOT-RUP',n,c[:12])
            n += 1
            if not c:
                return ('RUP',n)
            if not conflict and not ck.add_clause(c,no_return=False):
                conflict = True

def run(b,d):
    t0 = monotonic()
    stop = min(t0+18,start+282)
    base,P,fixed,variable = build(b,d)
    extra = set()
    rejected = 0
    with Glucose4(bootstrap_with=base) as s:
        while True:
            status = solve_until(s,stop)
            if status is not True:
                break
            model = set(s.get_model())
            rows = [sum(1<<j for j in I if i!=j and P[i,j] in model) for i in I]
            cuts = connectivity_clauses(arcset(rows,b,d),variable,fixed)
            if not cuts:
                print("DIRECT STRONG MODEL",b+1,d+1,rows,audit(rows,b,d),flush=True)
                return
            assert not cuts & extra
            rejected += 1
            extra.update(cuts)
            for c in sorted(cuts):
                s.add_clause(c)
    if status is False:
        final = base+list(map(list,sorted(extra)))
        # Fresh proof-producing solve so the trace has no incremental assumptions.
        with Glucose4(bootstrap_with=final,with_proof=True) as cert:
            verdict = solve_until(cert,min(t0+21,start+286))
            if verdict is False:
                result = check_rup(final,cert.get_proof() or [],min(t0+22,start+287))
            else:
                result = ('PROOF-LIMIT',)
        digest = sha256('\n'.join(' '.join(map(str,c))+' 0' for c in final).encode()).hexdigest()
    else:
        result,digest = ('SEARCH-LIMIT',),None
    print("b,d",b+1,d+1,"direct two-pair search",status,"rejected",rejected,
          "extra strong cuts",len(extra),"audit",result,"cnf",digest,
          "seconds",round(monotonic()-t0,2),flush=True)

for b in (5,6):
    for d in I:
        if d not in (0,4,b) and monotonic()<start+279:
            run(b,d)
```
