```python
from itertools import combinations
from multiprocessing import get_context
from time import monotonic
import numpy as np
from scipy.sparse.csgraph import shortest_path
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
rng = np.random.default_rng(4132804)
n, W = 28, 56
E = list(combinations(range(n), 2))
I, J = np.array(E).T
ids = np.zeros((n, n), dtype=np.int16)
ids[I,J] = ids[J,I] = np.arange(1,379)
S = np.array(list(combinations(range(n),6)), dtype=np.int16)
cycle = [(0,1),(1,2),(2,3),(3,4),(4,5),(0,5)]
path = [(0,5),(1,5),(1,4),(2,4),(2,3)]
def pattern(pairs, sign):
    return sign*np.stack([ids[S[:,i],S[:,j]] for i,j in pairs], axis=1)
C, P = pattern(cycle,-1), pattern(path,1)
assert len(C) == len(P) == 376740

old = np.triu(np.ones((27,27), dtype=np.int64),5)
for i,js in {1:(25,26),2:(7,8),3:(8,),4:(6,7,8,25,26),
             5:(6,7,8,9,25,26),21:(25,27),22:(25,26,27),23:(25,26)}.items():
    for j in js:
        old[i-1,j-1] ^= 1

def hint(r,p):
    ix = np.insert(np.arange(27),p,min(p,26))
    return np.r_[False,r[ix[I],ix[J]].astype(bool)]

def independent(x):
    red = {edge for t,edge in enumerate(E,1) if x[t]}
    mc,ap = [],[]
    for a,b,c,d,e,f in combinations(range(n),6):
        if all(z in red for z in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f))):
            mc.append((a+1,b+1,c+1,d+1,e+1,f+1))
        if all(z not in red for z in ((a,f),(b,f),(b,e),(c,e),(c,d))):
            ap.append((a+1,b+1,c+1,d+1,e+1,f+1))
    return mc,ap

def old_valid(r):
    rr = r @ r
    if np.any((rr @ rr @ r)*r):
        return False
    b = np.triu(1-r,1)
    q = b
    for _ in range(2):
        q = b*(q.cumsum(1)-q)
        q = b*(q[::-1].cumsum(0)[::-1]-q)
    return not q.any()

assert old_valid(old)
bestx = hint(old,5)
mc,ap = independent(bestx)
best = len(mc)+len(ap)
assert best == 2

# Resolve clauses on edges incident to p. A phase selects promising resolution
# parents; the resulting clauses are globally valid, independent of the phase.
def star(p):
    guards, aa, bb = [],[],[]
    other = np.zeros(379,dtype=np.int16)
    other[ids[p,:]] = np.arange(n)
    for pairs,mat in ((cycle,C),(path,P)):
        for role in range(6):
            rows = mat[S[:,role]==p]
            if not len(rows):
                continue
            inside = [i for i,z in enumerate(pairs) if role in z]
            outside = [i for i,z in enumerate(pairs) if role not in z]
            g = np.zeros((len(rows),4),dtype=np.int16)
            g[:,:len(outside)] = rows[:,outside]
            guards.append(g)
            u,v = rows[:,inside[0]],rows[:,inside[-1]]
            aa.append(2*other[np.abs(u)]+(u>0))
            bb.append(2*other[np.abs(v)]+(v>0))
    u,v = np.concatenate(aa),np.concatenate(bb)
    return np.concatenate(guards), (u^1)*W+v, (v^1)*W+u

extra = {}
def analyze(p, table, x):
    guards,k1,k2 = table
    truth = np.r_[x,~x[:0:-1]]
    active = np.flatnonzero(~truth[guards].any(1))
    source = np.full(W*W,-1,dtype=np.int32)
    source[k1[active]] = active
    source[k2[active]] = active
    adj = (source>=0).reshape(W,W)

    def reach(adj):
        d,pre = shortest_path(adj,method="FW",directed=True,unweighted=True,
                              return_predecessors=True)
        reach = np.isfinite(d)
        bad = np.flatnonzero(np.diag(reach[::2,1::2]) &
                             np.diag(reach[1::2,::2]))
        return reach,pre,bad

    def complete(reach):
        chosen = np.zeros(W,dtype=bool)
        for v in range(n):
            if v==p or chosen[2*v:2*v+2].any():
                continue
            z = 2*v+int(x[ids[p,v]])
            test = chosen | reach[z]
            if (test[::2]&test[1::2]).any():
                test = chosen | reach[z^1]
            assert not (test[::2]&test[1::2]).any()
            chosen = test
        y = x.copy()
        for v in range(n):
            if v!=p:
                y[ids[p,v]] = chosen[2*v+1]
        return y

    R,pre,bad = reach(adj)
    if not len(bad):
        return 0,complete(R),()

    cores = []
    for v in bad:
        used = set()
        for s,t in ((2*v,2*v+1),(2*v+1,2*v)):
            while t!=s:
                u = int(pre[s,t])
                assert u>=0
                used.add(int(source[u*W+t]))
                t = u
        guard = tuple(sorted(set(map(int,guards[list(used)].ravel()))-{0}))
        assert guard and not truth[list(guard)].any()
        extra.setdefault(guard,int(ids[p,v]))
        cores.append((guard,used))

    # A phase with at most one defect must violate a row of this particular
    # contradiction. Test each such row individually, respecting multiplicities.
    core = min(cores,key=lambda z:len(z[1]))[1]
    mult = np.bincount(np.minimum(k1[active],k2[active]),minlength=W*W)
    short = min((z[0] for z in cores),key=len)
    for q in sorted(core):
        if mult[min(k1[q],k2[q])] != 1:
            continue
        a = adj.copy()
        a.flat[k1[q]] = a.flat[k2[q]] = False
        R,_,bad = reach(a)
        if not len(bad):
            return 1,complete(R),short
    return 2,None,short  # certified lower bound, not an asserted exact minimum

oldedges = list(combinations(range(27),2))
classes = []
trials = 0
for p in range(n):
    table = star(p)
    r = old.copy()
    deadline = start+2.6*(p+1)
    first = True
    while first or (best and monotonic()<deadline):
        val,y,guard = analyze(p,table,hint(r,p))
        trials += 1
        if first:
            classes.append(val)
            first = False
        if val<best:
            rc,bp = independent(y)
            assert len(rc)+len(bp)==val
            best,bestx = val,y.copy()
            print("improved phase: position",p+1,"MC/AP",len(rc),len(bp),flush=True)
        if not best:
            break
        # Perturb the phase, prioritizing old edges that occur in a derived cut.
        moves = []
        for lit in guard:
            i,j = E[abs(lit)-1]
            assert p not in (i,j)
            moves.append((i-int(i>p),j-int(j>p)))
        rng.shuffle(moves)
        if rng.random()<0.3:
            moves = []
        moves.extend(oldedges[i] for i in rng.choice(len(oldedges),32,replace=False))
        for i,j in moves:
            r[i,j] ^= 1
            if old_valid(r):
                break
            r[i,j] ^= 1
        else:
            r = old.copy()
    if not best:
        break

print("original-witness phase classes by insertion position (0, 1, or >=2):",
      classes,flush=True)
print("phase trials",trials,"distinct globally implied clauses",len(extra),flush=True)
rc,bp = independent(bestx)
print("best phase: 376740 sextuples; red MC",rc,"blue AP",bp,flush=True)
if best<=1:
    print("phase RED =",[(i+1,j+1) for t,(i,j) in enumerate(E,1) if bestx[t]],flush=True)

def clauses():
    for c,p in zip(C,P):
        yield c.tolist()
        yield p.tolist()

def solve():
    with Glucose4(bootstrap_with=clauses(),with_proof=True) as g:
        for cl in extra:
            g.add_clause(cl)
        assert g.nof_vars()==378
        g.set_phases([z if bestx[z] else -z for z in range(1,379)])
        print("unrestricted SAT: 753480 original clauses; no fixed edges or assumptions",
              flush=True)
        ans = g.solve()
        print("solver result",ans,"statistics",g.accum_stats(),flush=True)
        if ans:
            positive = set(g.get_model())
            y = np.array([z in positive for z in range(379)])
            rc,bp = independent(y)
            assert not rc and not bp
            print("RED =",[(i+1,j+1) for z,(i,j) in enumerate(E,1) if y[z]],flush=True)
            print("certificate (376740,0,0)",flush=True)
        else:
            proof = g.get_proof()
            print("checking projection clauses and",len(proof),"proof lines",flush=True)
            with Minisat22(bootstrap_with=clauses()) as ck:
                for cl,pivot in extra.items():
                    a = [-z for z in cl]
                    assert not ck.propagate(assumptions=a+[pivot])[0]
                    assert not ck.propagate(assumptions=a+[-pivot])[0]
                    ck.add_clause(list(cl))
                for line in proof:
                    if line.startswith("d "):
                        continue
                    row = list(map(int,line.split()))
                    assert row and row[-1]==0
                    cl = row[:-1]
                    assert not ck.propagate(assumptions=[-z for z in cl])[0]
                    if not cl:
                        print("UNSAT verified through the empty clause",flush=True)
                        return
                    ck.add_clause(cl)
                print("proof did not reach a verified empty clause",flush=True)

proc = get_context("fork").Process(target=solve)
proc.start()
proc.join(max(1,280-(monotonic()-start)))
if proc.is_alive():
    proc.terminate()
    proc.join()
    print("wall limit: no completed solver certificate")
else:
    print("worker exit",proc.exitcode)
```
