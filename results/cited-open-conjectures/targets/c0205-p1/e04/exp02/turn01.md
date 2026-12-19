```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.formula import IDPool
from pysat.card import ITotalizer
from pysat.solvers import Minisat22

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def search(ncaps):
    faces = [(0, 2, 4), (0, 3, 5), (1, 2, 5)][:ncaps]
    n = 6 + 3*ncaps
    ALL = (1 << n) - 1
    caps = [tuple(range(6+3*i, 9+3*i)) for i in range(ncaps)]
    edges = set()
    def octa(pairs):
        for P, Q in combinations(pairs, 2):
            for u in P:
                for v in Q:
                    edges.update([(u,v), (v,u)])
    octa([(0,1),(2,3),(4,5)])
    for F,I in zip(faces,caps):
        octa(list(zip(F,I)))
    A = sorted(edges)
    idx = {e:i for i,e in enumerate(A)}
    pool = IDPool()
    arc = [pool.id() for e in A]
    out = [[i for i,(a,b) in enumerate(A) if a==u] for u in range(n)]
    inc = [[i for i,(a,b) in enumerate(A) if b==v] for v in range(n)]
    H = [sum(1<<A[i][1] for i in row) for row in out]
    ho = [pool.id() for v in H]
    hi = [pool.id() for v in H]
    heavy = [pool.id() for e in A]
    exc = [pool.id() for e in A]
    cnf = []
    for v in range(n):
        for row,h in [(out[v],ho[v]),(inc[v],hi[v])]:
            lits = [arc[i] for i in row]
            for t in combinations(lits,len(lits)-2):
                cnf.append(list(t))
            for t in combinations(lits,len(lits)-3):
                cnf.append([-h,*t])
            for t in combinations(lits,4):
                cnf.append([h,*(-a for a in t)])
        cnf.append([ho[v],hi[v]])
    for i,(u,v) in enumerate(A):
        z = heavy[i]
        for lit in (arc[i],ho[u],hi[v]):
            cnf.append([-z,lit])
        cnf.append([z,-arc[i],-ho[u],-hi[v]])

    port_specs = []
    for F,I in zip(faces,caps):
        choices = []
        specs = []
        for p in F:
            for entrance in (False,True):
                pair = [idx[p,x] if entrance else idx[x,p] for x in I if (p,x) in idx]
                assert len(pair)==2
                for i,j in [pair,pair[::-1]]:
                    z = pool.id()
                    choices.append(z)
                    cnf.extend([[-z,heavy[i]],[-z,-arc[j]]])
                    specs.append((i,j))
        cnf.append(choices)
        port_specs.append(specs)

    # After removing a heavy arc, every vertex still has each semidegree >=3.
    # This rejects partitions, not digraphs: check available exits on X and
    # available entrances on Y after ALL X->Y arcs have been removed.
    bad = [sum(1<<u for u in range(n) if (H[u]&~m).bit_count()<3)
           for m in range(1<<n)]
    delsets = [sum(1<<u for u in t) for d in range(3)
               for t in combinations(range(n),d)]
    options = [set() for e in A]
    parts = 0
    for S in delsets:
        if S.bit_count()!=2:
            continue
        U = ALL ^ S
        X = (U-1)&U
        while X:
            Y = U ^ X
            if (X.bit_count()>=2 and Y.bit_count()>=2 and
                not (X&bad[Y] or Y&bad[X])):
                parts += 1
                cross = sum(1<<idx[u,v] for u in bits(X) for v in bits(H[u]&Y))
                for i in bits(cross):
                    options[i].add(cross^(1<<i))
            X = (X-1)&U
    flags = {}
    counts = []
    for i,opts in enumerate(options):
        minimal = []
        for m in sorted(opts,key=lambda m:(m.bit_count(),m)):
            if not any((m&b)==b for b in minimal):
                minimal.append(m)
        counts.append(len(minimal))
        if 0 in minimal:
            continue
        lits = []
        for m in minimal:
            if m not in flags:
                flags[m] = pool.id()
                for j in bits(m):
                    cnf.append([-flags[m],-arc[j]])
            lits.append(flags[m])
        cnf.append([-heavy[i],exc[i],*lits])
    core = [i for i,(u,v) in enumerate(A) if u<6 and v<6]
    core_nonempty = pool.id()
    cnf.append([-core_nonempty,*[heavy[i] for i in core]])
    tot = ITotalizer(lits=exc,ubound=len(exc),top_id=pool.top)
    cnf.extend(tot.cnf.clauses)
    solver = Minisat22(bootstrap_with=cnf)
    print("HOST",n,"directed host arcs",len(A),"admissible ordered partitions",parts,
          "irredundant alternatives by arc",sorted(Counter(counts).items()),
          "vars",solver.nof_vars(),"clauses",solver.nof_clauses(),flush=True)
    learned = set()
    best = [len(A)+1,None]
    def reach(row,U):
        seen = todo = U & -U
        while todo:
            b = todo & -todo
            todo ^= b
            new = row[b.bit_length()-1] & U & ~seen
            todo |= new
            seen |= new
        return seen
    def inspect(row,rev,tag):
        union = [0]*(1<<n)
        dup = [0]*(1<<n)
        W = {}
        for X in range(1,1<<n):
            b = X & -X
            T = X ^ b
            r = row[b.bit_length()-1]
            union[X] = union[T]|r
            dup[X] = dup[T]|(union[T]&r)
            if X.bit_count() > n-3:
                continue
            N = union[X]&~X
            assert N.bit_count()>=3
            if N.bit_count()==3:
                for v in bits(N&~dup[X]):
                    t = rev[v]&X
                    assert t and t&(t-1)==0
                    W.setdefault(idx[t.bit_length()-1,v],(N^(1<<v),X))
        selected = {i for i,(u,v) in enumerate(A) if row[u]>>v&1}
        h = {i for i in selected if row[A[i][0]].bit_count()>3 and rev[A[i][1]].bit_count()>3}
        psets = [{i for i,j in specs if i in h and j not in selected} for specs in port_specs]
        assert all(psets) and not any(min(r.bit_count(),s.bit_count())<3 or
            r.bit_count()==s.bit_count()==3 for r,s in zip(row,rev))
        port = set.union(*psets)
        certified = set(W)
        assert selected-h <= certified and port <= certified
        removable = selected-certified
        hc = h&set(core)
        print(tag,"SAT; deletions passed",len(delsets),"arcs",len(selected),"heavy",len(h),
              "direct port",list(map(len,psets)),"other certified heavy",len((h&certified)-port),
              "central certified/selected",(len(hc&certified),len(hc)),
              "removable",len(removable),flush=True)
        if len(removable)<best[0] or tag=="central":
            if len(removable)<best[0]:
                best[:] = [len(removable),row[:]]
            print(" masks",row,"direct",[[A[i] for i in sorted(p)] for p in psets],
                  "other heavy certs (arc,S-mask,X-mask)",
                  [(A[i],*W[i]) for i in sorted((h&certified)-port)],
                  "removable arcs",[A[i] for i in sorted(removable)],flush=True)
        if not removable:
            print("COUNTEREXAMPLE certificates (arc,S-mask,X-mask)",
                  [(A[i],*W[i]) for i in sorted(selected)],flush=True)
        return len(removable)
    def attempt(tag, assumptions, seconds):
        deadline = monotonic()+seconds
        rejected = 0
        while monotonic()<deadline:
            solver.conf_budget(1800)
            result = solver.solve_limited(assumptions=assumptions)
            if result is None:
                continue
            if not result:
                print(tag,"UNSAT; rejected disconnected models",rejected,
                      "total connectivity clauses",len(learned),flush=True)
                return "unsat"
            model = {l for l in solver.get_model() if l>0}
            row,rev = [0]*n,[0]*n
            for i,(u,v) in enumerate(A):
                if arc[i] in model:
                    row[u] |= 1<<v
                    rev[v] |= 1<<u
            cuts = set()
            for S in delsets:
                U = ALL^S
                for rows,reverse in [(row,False),(rev,True)]:
                    T = reach(rows,U)
                    if T==U:
                        continue
                    X,Y = (U^T,T) if reverse else (T,U^T)
                    cuts.add(tuple(arc[idx[u,v]] for u in bits(X) for v in bits(H[u]&Y)))
            if cuts:
                assert not (cuts & learned)
                for c in sorted(cuts):
                    solver.add_clause(list(c))
                learned.update(cuts)
                rejected += 1
            else:
                r = inspect(row,rev,tag)
                return r
        print(tag,"UNKNOWN; time budget; total connectivity clauses",len(learned),flush=True)
        return "unknown"
    r = attempt("full",[-tot.rhs[0]],28)
    if r==0:
        solver.delete(); tot.delete()
        return
    attempt("central",[core_nonempty,*[-exc[i] for i in core]],12)
    attempt("ports only",[],6)
    inside = [i for i,(u,v) in enumerate(A) if u in caps[0] and v in caps[0]]
    attempt("first cap internal arcs critical",[-exc[i] for i in inside],10)
    if best[1] is not None:
        lo = 1 if r=="unsat" else 0
        hi = best[0]
        while lo<hi:
            mid = (lo+hi)//2
            val = attempt("at most %d removable"%mid,[-tot.rhs[mid]],12)
            if val=="unknown":
                break
            if val=="unsat":
                lo = mid+1
            else:
                assert val<=mid
                hi = val
        print("optimum removable interval",[lo,hi],"best masks",best[1],flush=True)
    solver.delete()
    tot.delete()

for ncaps in (2,3):
    search(ncaps)
```
