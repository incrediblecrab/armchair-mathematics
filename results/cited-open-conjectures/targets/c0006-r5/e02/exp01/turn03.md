```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
from itertools import combinations
from time import monotonic
from multiprocessing import get_context
import numpy as np
from pysat.solvers import Cadical195, Minisat22

start = monotonic()
rng = np.random.default_rng(4132803)
n = 28
edges = list(combinations(range(n), 2))
upper = np.triu(np.ones((n,n)), 1)
flips = {(i,j) for i,js in {
    1:(25,26), 2:(7,8), 3:(8,), 4:(6,7,8,25,26), 5:(6,7,8,9,25,26),
    21:(25,27), 22:(25,26,27), 23:(25,26)
}.items() for j in js}
old = np.triu(np.ones((27,27)), 5)
for i,j in flips:
    old[i-1,j-1] = 1-old[i-1,j-1]

def duplicate(v,h):
    ix = np.insert(np.arange(27),v,v)
    r = old[np.ix_(ix,ix)].copy()
    r[v,v+1] = h
    return r

def independent(r):
    red = {(i,j) for i,j in edges if r[i,j]}
    rc, bp = [], []
    for a,b,c,d,e,f in combinations(range(n),6):
        if all(z in red for z in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f))):
            rc.append(tuple(x+1 for x in (a,b,c,d,e,f)))
        if all(z not in red for z in ((a,f),(b,f),(b,e),(c,e),(c,d))):
            bp.append(tuple(x+1 for x in (a,b,c,d,e,f)))
    return rc,bp

def scan(x,t):
    return x.cumsum(1)-x if t%2==0 else x[::-1].cumsum(0)[::-1]-x

def adj(x,t):
    return x[:,::-1].cumsum(1)[:,::-1]-x if t%2==0 else x.cumsum(0)-x

def data(r):
    b = upper-r
    rr = [np.eye(n), r]
    for _ in range(4):
        rr.append(rr[-1] @ r)
    p, tail = [b], []
    for t in range(4):
        tail.append(scan(p[-1],t))
        p.append(b*tail[-1])
    return rr,p,tail,int((rr[5]*r).sum()),int(p[4].sum())

def weighted_index(w):
    return int(np.searchsorted(w.cumsum(), rng.integers(int(w.sum())), side="right"))

# Sample a violated original clause for a temporary local-search penalty.
def sample_violation(r,rr,p,mc,ap):
    if rng.integers(mc+ap) < mc:
        i,j = divmod(weighted_index((rr[5]*r).ravel()),n)
        row = [i*n+j]
        for k in (4,3,2,1):
            u = weighted_index(r[i]*rr[k][:,j])
            row.append(i*n+u)
            i = u
        return row+[i*n+j], True
    i,j = divmod(weighted_index(p[4].ravel()),n)
    row = [i*n+j]
    for t in (3,2,1,0):
        if t%2:
            i += 1+weighted_index(p[t][i+1:,j])
        else:
            j = weighted_index(p[t][i,:j])
        row.append(i*n+j)
    return row+[n*n-1], False  # padding is an always-blue diagonal entry

seeds = []
for v in range(27):
    for h in (0,1):
        r = duplicate(v,h)
        *_,m,a = data(r)
        seeds.append((m+a,v,h,r))
seeds.sort(key=lambda z:z[:3])
best,_,_,bestx = seeds[0]
print("initial best:",best,flush=True)

# Search for better phases using exact single-flip differences of both
# multilinear copy counts. No edge is held fixed, even temporarily in SAT.
iterations = restarts = 0
while best and monotonic()-start < 115:
    restarts += 1
    r = (bestx if restarts%3 else seeds[int(rng.integers(16))][3]).copy()
    hist = np.zeros((96,6),dtype=int)
    redkind = np.zeros((96,1),dtype=bool)
    used = writes = 0
    tabu = np.zeros((n,n),dtype=int)
    for step in range(1800):
        rr,p,tail,mc,ap = data(r)
        if mc+ap < best:
            best, bestx = mc+ap,r.copy()
            print("new best at step",iterations,"MC/AP",mc,ap,flush=True)
        if not best or monotonic()-start >= 115:
            break
        iterations += 1
        dr = rr[5].copy()
        for k in range(5):
            dr += rr[k].T @ r @ rr[4-k].T
        w = np.ones_like(r)
        db = np.zeros_like(r)
        for t in (3,2,1,0):
            db += w*tail[t]
            w = adj(w*p[0],t)
        db += w
        delta = (1-2*r)*(dr-db)
        if used:
            H = hist[:used]
            bad = r.ravel()[H] != redkind[:used]
            cnt = bad.sum(1)
            dec = H[cnt==0].ravel()
            inc = H[bad & (cnt==1)[:,None]]
            delta.flat[:] += (np.bincount(inc,minlength=n*n) -
                              np.bincount(dec,minlength=n*n))
        hit = (r*dr+p[0]*db)>0
        legal = hit & ((tabu<=step) | ((mc+ap+(1-2*r)*(dr-db))<best))
        if not legal.any():
            legal = hit
        low = delta[legal].min()
        if low>=0:
            row,col = sample_violation(r,rr,p,mc,ap)
            slot = writes%len(hist)
            hist[slot],redkind[slot,0] = row,col
            writes += 1
            used = min(writes,len(hist))
        choices = np.flatnonzero(legal if low>=0 and rng.random()<0.065
                                 else legal & (delta==low))
        u = int(rng.choice(choices))
        r.flat[u] = 1-r.flat[u]
        tabu.flat[u] = step+int(rng.integers(3,12))

rc,bp = independent(bestx)
assert len(rc)+len(bp)==best
near = min(seeds,key=lambda s:np.count_nonzero(s[3]!=bestx))
print("phase walks",restarts,"iterations",iterations,"checked 376740 sextuples",
      "MC/AP",len(rc),len(bp),flush=True)
print("duplicate old vertex",near[1]+1,"mutual red",near[2],"then flip",
      [(i+1,j+1) for i,j in edges if near[3][i,j]!=bestx[i,j]],
      "MC sextuples",rc,"AP sextuples",bp,flush=True)
if not best:
    print("verified RED =",[(i+1,j+1) for i,j in edges if bestx[i,j]],flush=True)

ids = [[0]*n for _ in range(n)]
for z,(i,j) in enumerate(edges,1):
    ids[i][j] = z
def clauses():
    for a,b,c,d,e,f in combinations(range(n),6):
        yield [-ids[a][b],-ids[b][c],-ids[c][d],-ids[d][e],-ids[e][f],-ids[a][f]]
        yield [ids[a][f],ids[b][f],ids[b][e],ids[c][e],ids[c][d]]

def cdcl():
    with Cadical195(with_proof=True) as g:
        for count,cl in enumerate(clauses(),1):
            g.add_clause(cl)
        assert count==753480 and g.nof_vars()==378
        g.set_phases([z if bestx[i,j] else -z for z,(i,j) in enumerate(edges,1)])
        print("CaDiCaL: full unrestricted CNF, 378 variables, 753480 clauses",flush=True)
        ans = g.solve()
        print("solver result",ans,"statistics",g.accum_stats(),flush=True)
        if ans:
            positive = set(g.get_model())
            r = np.zeros_like(bestx)
            for z,(i,j) in enumerate(edges,1):
                r[i,j] = z in positive
            rc,bp = independent(r)
            assert not rc and not bp
            print("RED =",[(i+1,j+1) for i,j in edges if r[i,j]],flush=True)
            print("independent certificate (376740, 0, 0)",flush=True)
        else:
            proof = g.get_proof()
            print("proof lines",len(proof),flush=True)
            with Minisat22(bootstrap_with=clauses()) as check:
                additions = 0
                for line in proof:
                    if line.startswith("d "):
                        continue
                    row = list(map(int,line.split()))
                    assert row and row[-1]==0
                    cl = row[:-1]
                    ok,_ = check.propagate(assumptions=[-z for z in cl])
                    if ok:
                        print("not verified by RUP at addition",additions+1,flush=True)
                        return
                    additions += 1
                    if not cl:
                        print("verified empty clause; RUP additions",additions,flush=True)
                        return
                    check.add_clause(cl)
                print("no verified empty clause",flush=True)

worker = get_context("fork").Process(target=cdcl)
worker.start()
worker.join(max(1,280-(monotonic()-start)))
if worker.is_alive():
    worker.terminate()
    worker.join()
    print("wall limit: no completed SAT certificate or UNSAT proof from CaDiCaL.")
else:
    print("CaDiCaL worker exit",worker.exitcode)
```
