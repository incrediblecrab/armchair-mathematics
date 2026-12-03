```python
from itertools import combinations
from time import monotonic
from pysat.card import CardEnc, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

V = range(18)
X = set(range(9))
Y = set(range(9,18))
s,t = 8,17
bags = [{0,1,9,10}, {2,3,4,11,12,13}, {5,6,7,14,15,16}]
forward = {(i,i+9) for i in (0,1,2,3,5,6,7)}
bridges = [
    [(u,v) for u in (9,10) for v in (2,4)],
    [(u,0) for u in (11,12,13)],
    [(u,v) for u in (14,15) for v in (2,3,4)],
    [(u,5) for u in (11,12,13)]
]
B = set().union(*bridges)
F = (1<<18)-1
deletions = [sum(1<<i for i in z) for k in range(3) for z in combinations(V,k)]
assert len(deletions)==172

def reach(rows, root, allowed):
    seen = todo = 1<<root
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & allowed & ~seen
        todo |= new
        seen |= new
    return seen

def inspect(edges):
    rows, rev = [0]*18, [0]*18
    for u,v in edges:
        rows[u] |= 1<<v
        rev[v] |= 1<<u
    assert all((rows[i].bit_count(),rev[i].bit_count()) ==
               ((3,4) if i in X else (4,3)) for i in V)
    bad = set()
    for S in deletions:
        A = F^S
        root = (A & -A).bit_length()-1
        for R,back in ((rows,False),(rev,True)):
            P = reach(R,root,A)
            if P != A:
                bad.add((A^P,P) if back else (P,A^P))
    if bad:
        return bad,None
    cert = {}
    for u,v in sorted(edges):
        R = rows.copy()
        R[u] ^= 1<<v
        for S in deletions:
            if S & ((1<<u)|(1<<v)):
                continue
            P = reach(R,u,F^S)
            if not (P>>v)&1:
                Q = F^S^P
                assert [(a,b) for a,b in edges if P>>a&1 and Q>>b&1] == [(u,v)]
                cert[u,v] = (S,P)
                break
    return None,(rows,cert)

def run(matched, seconds):
    deadline = monotonic()+seconds
    pool = IDPool()
    C = []
    def card(lits,b,equal=False):
        fn = CardEnc.equals if equal else CardEnc.atmost
        C.extend(fn(lits=lits,bound=b,vpool=pool).clauses)
    a = {}
    for u in V:
        for v in V:
            e = u,v
            if u==v or (u in X and v in Y and e not in forward):
                continue
            if e in B or s in e or t in e or any(u in G and v in G for G in bags):
                a[e] = pool.id()
    C.extend([[a[e]] for e in forward])
    for group in bridges:
        card([a[e] for e in group],1,True)
    for i,j,ix in ((0,2,1),(1,3,0)):
        for e in bridges[i]:
            for f in bridges[j]:
                if e[ix]==f[ix]:
                    C.append([-a[e],-a[f]])
    # If the unmatched middle X is the left head, the two matched
    # middle pairs can still be interchanged: normalize the right head to 2.
    for e in bridges[0]:
        for f in bridges[2]:
            if e[1]==4 and f[1]!=2:
                C.append([-a[e],-a[f]])
    unmatched = [a[e] for e in B if 4 in e or 13 in e]
    C.extend([[-z] for z in unmatched] if matched else [unmatched])
    for i in V:
        card([z for (u,v),z in a.items() if u==i],3 if i in X else 4,True)
        card([z for (u,v),z in a.items() if v==i],4 if i in X else 3,True)
    for G in (bags[0],bags[2]):
        for sep in (s,t):
            C.append([a[u,v] for u,v in a if u==sep and v in G])
            C.append([a[u,v] for u,v in a if v==sep and u in G])

    # For every nonplanted heavy arc either pay one loss or exhibit a
    # partition P,S,Q, |S|<=2, with that arc the unique P->Q crossing.
    loss = []
    for (u,v),z in a.items():
        if u not in Y or v not in X or (u,v) in B:
            continue
        d = pool.id()
        loss.append(d)
        C.append([-d,z])
        P,Q,H = [[pool.id() for _ in V] for _ in range(3)]
        for i in V:
            C.extend([[P[i],Q[i],H[i]],[-P[i],-Q[i]],[-P[i],-H[i]],[-Q[i],-H[i]]])
        card(H,2)
        C.extend([[-z,d,P[u]],[-z,d,Q[v]]])
        for (i,j),w in a.items():
            if (i,j)!=(u,v):
                C.append([-P[i],-Q[j],-w])
    tot = ITotalizer(lits=loss,ubound=12,top_id=pool.top)
    C.extend(tot.cnf.clauses)
    name = "all middle endpoints on matching" if matched else "at least one middle endpoint off matching"
    lo,hi,best = 0,13,None
    learned = set()
    spent = {}
    print("CASE",name,flush=True)
    with Solver(name='g4',bootstrap_with=C) as sol:
        while lo<hi and monotonic()<deadline:
            if best is None and 12 not in spent:
                b = 12
            elif 0 not in spent and lo==0:
                b = 0
            else:
                mid = (lo+hi-1)//2
                b = min(range(lo,hi), key=lambda j:(spent.get(j,0)//10,abs(j-mid)))
            start = monotonic()
            stop = min(deadline,start+12)
            ans = None
            while monotonic()<stop:
                sol.conf_budget(1800)
                ans = sol.solve_limited(assumptions=[] if b==12 else [-tot.rhs[b]])
                if ans is None:
                    continue
                if not ans:
                    lo = max(lo,b+1)
                    print(" UNSAT losses <=",b,flush=True)
                    break
                m = set(sol.get_model())
                edges = {e for e,z in a.items() if z in m}
                bad,obj = inspect(edges)
                if bad:
                    clauses = {tuple(z for (i,j),z in a.items() if P>>i&1 and Q>>j&1)
                               for P,Q in bad}
                    assert clauses-learned
                    for cl in clauses-learned:
                        sol.add_clause(list(cl))
                    learned |= clauses
                    continue
                rows,cert = obj
                heavy = {e for e in edges if e[0] in Y and e[1] in X}
                private = heavy & cert.keys()
                assert len(heavy)==16 and len(edges)==63 and edges&B <= private
                assert len(cert)==47+len(private) and 16-len(private)<=b
                if 16-len(private)<hi:
                    hi = 16-len(private)
                    best = rows,cert,edges,private
                    print(" SAT: additional private",12-hi,"of 12; 172/172 strong",flush=True)
                break
            spent[b] = spent.get(b,0)+(monotonic()-start)
    tot.delete()
    print("RESULT",name,"min loss bounds",lo,hi,"lazy cuts",len(learned),flush=True)
    if best:
        rows,cert,edges,private = best
        print("rows",rows,"planted",sorted(edges&B))
        print("certificates (arc,S-mask,P-mask); Q=complement of S union P:",
              [(e,*cert[e]) for e in sorted(cert if hi==0 else private)])
    print(flush=True)
    return hi==0

found = run(True,132)
if not found:
    run(False,132)
```
