```python
from itertools import combinations
from hashlib import sha256
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

V = tuple(range(14))
P, Q = V[:7], V[7:]
def mask(vertices):
    return sum(1 << v for v in vertices)
def members(m):
    return tuple(v for v in V if m >> v & 1)

ALL, PM, QM = mask(V), mask(P), mask(Q)
H = ((7,0),(8,0),(8,1),(9,1),(9,2),(10,2),
     (11,3),(11,4),(12,4),(12,5),(13,5),(13,6))
xsize = (3,7,5,5,7,3, 8,4,6,6,4,8)
deletions = [mask(s) for d in range(4) for s in combinations(V,d)]
assert len(deletions) == 470

# Enumerate leaf witnesses before SAT. Retain every partition compatible
# with the fixed heavy arcs and the high degree at the leaf itself.
domains = {}
for (u,v), nx in zip(H,xsize):
    if min(nx,11-nx) != 3:
        continue
    tail = nx == 3
    a,b = (u,v) if tail else (v,u)
    cuts = []
    tested = 0
    for extra in combinations([i for i in V if i not in (a,b)],2):
        small = mask((a,)+extra)
        for sep in combinations(members(ALL & ~small & ~(1<<b)),3):
            tested += 1
            s = mask(sep)
            large = ALL ^ small ^ s
            x,y = (small,large) if tail else (large,small)
            if any((x>>i & 1) and (y>>j & 1)
                   for i,j in H if (i,j)!=(u,v)):
                continue
            # The leaf has just one heavy neighbor and needs >=4 others.
            available = (QM & ~y) if tail else (PM & ~x)
            if (available & ~(1<<a)).bit_count() >= 4:
                cuts.append((x,s,y))
    domains[u,v] = cuts
    parts = sorted({members(x if tail else y) for x,s,y in cuts})
    # For each low vertex in the small side, list every possible same-class
    # neighbor in the required direction, over the retained witnesses.
    forced = {}
    low = P if tail else Q
    for z in low:
        if cuts and all((x if tail else y)>>z & 1 for x,s,y in cuts):
            forced[z] = sorted({w for x,s,y in cuts for w in low if w!=z
                                and not ((y if tail else x)>>w & 1)})
    print("leaf", (u,v), "enumerated", tested, "retained", len(cuts),
          "small sides", parts, "possible same-class neighbors", forced, flush=True)

def reach(adj, live, root):
    seen = todo = 1<<root
    while todo:
        b = todo & -todo
        todo ^= b
        new = adj[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def experiment(ell):
    pool, F = IDPool(), []
    A = {(i,j):pool.id(('a',i,j)) for i in V for j in V if i!=j}
    def card(lits, bound, exact=True):
        enc = CardEnc.equals if exact else CardEnc.atleast
        F.extend(enc(lits=list(lits), bound=bound, vpool=pool,
                     encoding=EncType.seqcounter).clauses)

    for i in Q:
        for j in P:
            F.append([A[i,j] if (i,j) in H else -A[i,j]])
    for z in V:
        incoming = [A[i,z] for i in V if i!=z]
        outgoing = [A[z,j] for j in V if j!=z]
        card(outgoing if z in P else incoming,4)
        card(incoming if z in P else outgoing,5,False)
    card([A[i,j] for i in P for j in Q],ell)

    X, Y = {}, {}
    for e,nx in zip(H,xsize):
        u,v = e
        x = X[e] = [pool.id(('x',e,i)) for i in V]
        y = Y[e] = [pool.id(('y',e,i)) for i in V]
        F.extend([[x[u]], [y[v]]])
        F.extend([[-x[i],-y[i]] for i in V])
        card(x,nx)
        card(y,11-nx)
        for (i,j),lit in A.items():
            if (i,j)!=e:
                F.append([-x[i],-y[j],-lit])
        if e in domains:
            choices = []
            for t,(xm,sm,ym) in enumerate(domains[e]):
                c = pool.id(('leaf',e,t))
                choices.append(c)
                for i in V:
                    F.append([-c, x[i] if xm>>i & 1 else -x[i]])
                    F.append([-c, y[i] if ym>>i & 1 else -y[i]])
            F.append(choices)
    for e,f in combinations(H,2):
        if e[0]==f[0]:
            F.extend([[-Y[e][i],-Y[f][i]] for i in V])
        if e[1]==f[1]:
            F.extend([[-X[e][i],-X[f][i]] for i in V])

    models = added = 0
    with Solver(name='g4', with_proof=True) as sol:
        sol.append_formula(F)
        while sol.solve():
            models += 1
            pos = {i for i in sol.get_model() if i>0}
            arcs = {e for e,a in A.items() if a in pos}
            out = [mask(j for j in V if (i,j) in arcs) for i in V]
            inc = [mask(i for i in V if (i,j) in arcs) for j in V]
            bad, connectivity = set(), []
            for s in deletions:
                live = ALL ^ s
                root = (live & -live).bit_length()-1
                f,b = reach(out,live,root),reach(inc,live,root)
                connectivity.append((s,f,b))
                if f!=live:
                    bad.add((f,live^f))
                if b!=live:
                    bad.add((live^b,b))
            if bad:
                for x,y in sorted(bad):
                    clause = [A[i,j] for i in members(x) for j in members(y)]
                    F.append(clause)
                    sol.add_clause(clause)
                added += len(bad)
                continue

            deg = [(inc[i].bit_count(),out[i].bit_count()) for i in V]
            assert all(o==4 and d>=5 for d,o in deg[:7])
            assert all(d==4 and o>=5 for d,o in deg[7:])
            assert {(i,j) for i,j in arcs if i in Q and j in P} == set(H)
            assert sum(i in P and j in Q for i,j in arcs)==ell
            critical = []
            for u,v in sorted(arcs):
                reduced = out.copy()
                reduced[u] ^= 1<<v
                for s in deletions:
                    if s.bit_count()!=3 or s & mask((u,v)):
                        continue
                    live = ALL ^ s
                    x = reach(reduced,live,u)
                    if not (x>>v & 1):
                        y = live ^ x
                        assert {(i,j) for i,j in arcs if x>>i & 1 and y>>j & 1}=={(u,v)}
                        critical.append((u,v,x,s,y))
                        break
                else:
                    raise AssertionError(("noncritical",u,v))
            print("SAT",ell,"out masks",out,"(in,out)",deg,
                  "deletion,forward,reverse",connectivity,
                  "arc tail,head,X,S,Y",critical,flush=True)
            return
        proof = sol.get_proof()

    # Independent reverse-unit-propagation replay. Ignoring deletions is
    # sound: every added clause must follow by UP from certified clauses.
    checked = 0
    digest = sha256()
    with Solver(name='m22', bootstrap_with=F) as checker:
        for line in proof:
            toks = line.split()
            if not toks or toks[0]=='d':
                continue
            vals = list(map(int,toks))
            assert vals[-1]==0
            c = vals[:-1]
            ok,_ = checker.propagate(assumptions=[-lit for lit in c])
            assert not ok, ("non-RUP addition",ell,checked,c)
            checker.add_clause(c)
            digest.update((' '.join(map(str,vals))+'\n').encode())
            checked += 1
        assert not checker.propagate()[0], ("empty clause not certified",ell)
    print("UNSAT",ell,"variables",pool.top,"clauses",len(F),"models",models,
          "SCC cuts added",added,"checked RUP additions",checked,
          "RUP SHA256",digest.hexdigest(),flush=True)

for ell in (4,5):
    experiment(ell)
```
