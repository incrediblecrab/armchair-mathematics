```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

start = monotonic()
V = range(12)
ALL = (1 << 12) - 1
F = 7 << 9
bit = [1 << v for v in V]
def mask(vs):
    return sum(bit[v] for v in vs)

E = [(u,v) for u in V for v in V if u != v and
     (max(u,v) >= 9 or (u//3 <= v//3 and u%3 <= v%3))]
assert len(E) == 87
I = {e:i+1 for i,e in enumerate(E)}
deletions = [mask(s) for k in range(3) for s in combinations(V,k)]
assert len(deletions) == 79

# The grid minimum is low-in, its maximum low-out. Quotient the other
# role choices by feedback permutations, grid transpose, and order duality
# accompanied by arc reversal (which interchanges the degree roles).
orbits = defaultdict(list)
for rest in combinations([v for v in V if v not in (0,8)],5):
    A = bit[8] | mask(rest)
    images = []
    for p in permutations(range(9,12)):
        for t in (0,1):
            for d in (0,1):
                m = 0
                for v in V:
                    w = (v%3*3+v//3 if t else v) if v<9 else p[v-9]
                    if d and w<9:
                        w = 8-w
                    if bool(A & bit[v]) != bool(d):
                        m |= bit[w]
                images.append(m)
    orbits[min(images)].append(A)
assert sum(map(len,orbits.values())) == 252

# In a heavy-arc witness, X and Y must each meet F. Otherwise a sink
# of D[X], or a source of D[Y], has insufficient degree: even the
# exceptional tail/head needs four neighbors. The mandatory arcs F->0
# and 8->F are not heavy, so none may cross the witness cut.
xs, ys = [], []
for s in deletions:
    if s.bit_count() != 2:
        continue
    r = ALL ^ s
    x = (r-1) & r
    while x:
        y = r ^ x
        if x & F and y & F and not y & 1 and not x & bit[8]:
            xs.append(x)
            ys.append(y)
        x = (x-1) & r
X, Y = np.array(xs), np.array(ys)
cross = np.column_stack([((X & bit[u]) != 0) & ((Y & bit[v]) != 0) for u,v in E])
pop = np.array([m.bit_count() for m in range(4096)],dtype=np.int16)

def reach(rows, root, alive):
    seen = todo = root
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & alive & ~seen
        todo |= new
        seen |= new
    return seen

def adj(chosen):
    rows, cols = [0]*12, [0]*12
    for u,v in chosen:
        rows[u] |= bit[v]
        cols[v] |= bit[u]
    return rows,cols

def failed_cuts(rows,cols):
    bad = set()
    for s in deletions:
        r = ALL ^ s
        root = r & -r
        x = reach(rows,root,r)
        y = reach(cols,root,r)
        if x != r:
            bad.add((x,r^x))
        if y != r:
            bad.add((r^y,y))
    return bad

def certify(chosen,A):
    rows,cols = adj(chosen)
    assert not failed_cuts(rows,cols)
    deg = [(cols[v].bit_count(),rows[v].bit_count()) for v in V]
    assert all((i>=4 and o==3) if A&bit[v] else
               (i==3 and o>=4) for v,(i,o) in enumerate(deg))
    cert = []
    for u,v in chosen:
        rows[u] ^= bit[v]
        for s in deletions:
            if s & (bit[u]|bit[v]):
                continue
            x = reach(rows,bit[u],ALL^s)
            if not x & bit[v]:
                cert.append((u,v,s,x))
                break
        else:
            raise AssertionError(("removable",u,v))
        rows[u] |= bit[v]
    print("COUNTEREXAMPLE row masks",rows,"degrees (in,out)",deg,
          "strong deletions passed",len(deletions),
          "certificates (tail,head,S mask,X mask)",cert,flush=True)

def test(A):
    B = ALL ^ A
    P = IDPool(start_from=88)
    outmin = [3 if A&b else 4 for b in bit]
    inmin = [4 if A&b else 3 for b in bit]
    H = [i for i,(u,v) in enumerate(E) if B&bit[u] and A&bit[v]]
    Q = [i for i,(u,v) in enumerate(E) if A&bit[u] and B&bit[v]]
    with Solver(name="g4") as sol:
        def card(ids,k,typ):
            if (typ=="atmost" and len(ids)<=k) or (typ=="atleast" and k<=0):
                return
            if len(ids)<k:
                sol.add_clause([])
                return
            sol.append_formula(getattr(CardEnc,typ)(ids,bound=k,vpool=P).clauses)
        for v in V:
            for ids,k in (([I[e] for e in E if e[0]==v],outmin[v]),
                          ([I[e] for e in E if e[1]==v],inmin[v])):
                card(ids,k,"atleast")
                if k==3:
                    card(ids,3,"atmost")
        # Mader's heavy forest has twelve vertices, so h<=11.
        # The six heavy-out rows send >=24 arcs, and exactly 18-q
        # of those enter B, so h>=6+q.
        card([i+1 for i in H],11,"atmost")
        card([i+1 for i in Q],5,"atmost")
        for group in (H,Q):
            for s in deletions:
                if s.bit_count()==2:
                    sol.add_clause([i+1 for i in group
                                    if not s & (bit[E[i][0]] | bit[E[i][1]])])
        if not sol.solve():
            return ("base-UNSAT",0,0,0)
        allowed = np.array([sol.solve(assumptions=[i+1]) for i in range(len(E))])
        forced = np.array([ok and not sol.solve(assumptions=[-i-1])
                           for i,ok in enumerate(allowed)])
        rows,cols = adj([e for i,e in enumerate(E) if allowed[i]])
        # Capacities after ALL crossing arcs are suppressed. Restoring a
        # single heavy e can repair a deficit of one at its own ends only.
        oc = np.array([np.where(X&bit[v],rows[v] & ~Y,rows[v]) for v in V])
        ic = np.array([np.where(Y&bit[v],cols[v] & ~X,cols[v]) for v in V])
        od = np.maximum(0,np.array(outmin)[:,None]-pop[oc])
        ind = np.maximum(0,np.array(inmin)[:,None]-pop[ic])
        og,ig = od.sum(axis=0),ind.sum(axis=0)
        nf = cross[:,forced].sum(axis=1)
        valid = (og<=1) & (ig<=1)
        for side,cap,other,limit in ((A,oc,A,5),(B,ic,B,5),
                                      (B,oc,B,11),(A,ic,A,11)):
            ix = [v for v in V if side&bit[v]]
            k = 3 if limit==5 else 4
            valid &= np.maximum(0,k-pop[cap[ix]&other]).sum(axis=0)<=limit
        packed = np.packbits(cross & allowed,axis=1,bitorder="little")
        masks = [int.from_bytes(row.tobytes(),"little") for row in packed]
        witnesses = 0
        possible_heavy = 0
        for i in H:
            if not allowed[i]:
                continue
            u,v = E[i]
            ok = valid & cross[:,i] & (nf<=int(forced[i])) & (og==od[u]) & (ig==ind[v])
            choices = {masks[j] ^ (1<<i) for j in np.flatnonzero(ok)}
            # A witness forbidding a superset of another one's arcs is redundant.
            kept, sels = [], []
            for m in sorted(choices,key=lambda a:(a.bit_count(),a)):
                if any((a&m)==a for a in kept):
                    continue
                neg = []
                z = m
                while z:
                    b = z & -z
                    neg.append(-b.bit_length())
                    z ^= b
                if not sol.solve(assumptions=[i+1]+neg):
                    continue
                kept.append(m)
                w = P.id()
                sels.append(w)
                for lit in neg:
                    sol.add_clause([-w,lit])
            witnesses += len(sels)
            possible_heavy += bool(sels)
            sol.add_clause([-i-1]+sels)
            if not sol.solve():
                return ("witness-UNSAT",witnesses,possible_heavy,0)
        cuts = 0
        while sol.solve():
            model = set(sol.get_model())
            chosen = [e for i,e in enumerate(E,1) if i in model]
            bad = failed_cuts(*adj(chosen))
            if not bad:
                certify(chosen,A)
                return ("SAT",witnesses,possible_heavy,cuts)
            for x,y in bad:
                sol.add_clause([I[u,v] for u,v in E if x&bit[u] and y&bit[v]])
            cuts += len(bad)
        return ("connectivity-UNSAT",witnesses,possible_heavy,cuts)

stats, weighted = Counter(), Counter()
print("labelled assignments",252,"orbits",len(orbits),"structural cut templates",len(X),
      flush=True)
for j,A in enumerate(sorted(orbits)):
    if monotonic()-start > 268:
        print("unprocessed representative masks",sorted(orbits)[j:],flush=True)
        break
    ans = test(A)
    stats[ans[0]] += 1
    weighted[ans[0]] += len(orbits[A])
    print("A mask",A,"multiplicity",len(orbits[A]),"result/witnesses/live-heavy/cuts",
          ans,"elapsed",round(monotonic()-start,1),flush=True)
    if ans[0]=="SAT":
        break
print("orbit totals",dict(stats),"labelled totals",dict(weighted),flush=True)
```
