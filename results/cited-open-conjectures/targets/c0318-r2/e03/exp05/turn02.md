```python
from pathlib import Path
wdir = Path("/tmp/tri13_bundles_60qtbmjw")
assert (wdir/"d3.npz").is_file()
src = r'''
from array import array
from pathlib import Path
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, eye, hstack

def certificate(wdir, d, deadline):
    z = np.load(wdir/f"d{d}.npz")
    m, w, O, P, pm, h = (z[k] for k in ("m","w","O","P","pm","h"))
    a = len(m)
    mask = list(map(int,np.r_[m,pm]))
    weight = np.r_[w,h].astype(np.int64)
    v = len(weight)
    # A conflict clique can supply at most one vertex to a selection.
    # Enumerate just those cliques whose ear masks partition all 13 centers.
    def bitset(xs):
        return sum(1<<int(i) for i in xs)
    adj = [bitset(np.flatnonzero(~row)) for row in np.block([
        [O, P.T], [P, np.ones((len(h),len(h)),bool)]])]
    at = [bitset(i for i,s in enumerate(mask) if s>>j&1) for j in range(13)]
    exact = [0]*8192
    for i,s in enumerate(mask):
        exact[s] |= 1<<i
    D = array('H')
    path = []
    def walk(left, ok):
        if left.bit_count() <= 3:
            q = ok & exact[left]
            while q:
                b = q & -q
                q -= b
                D.extend(path + [b.bit_length()-1] + [v]*(5-len(path)))
            return
        q = ok & at[(left&-left).bit_length()-1]
        while q:
            b = q & -q
            q -= b
            i = b.bit_length()-1
            r = left ^ mask[i]
            if not r:
                D.extend(path + [i] + [v]*(5-len(path)))
            elif r.bit_count()>=2:
                path.append(i)
                walk(r, ok & adj[i])
                path.pop()
    walk(8191, (1<<v)-1)
    C = np.frombuffer(D,dtype=np.uint16).reshape(-1,6)
    count = len(C)
    print("d",d,"partition cliques",count,flush=True)
    if not count:
        return
    rng = np.random.default_rng(413+d)
    perm = rng.permutation(count)
    # Seed with uniform cliques and with cliques incident to rare vertices.
    used = np.zeros(count,bool)
    used[perm[:3500]]=True
    for j in range(6):
        order = np.argsort(C[perm,j], kind="stable")
        ix = perm[order]
        vals = C[ix,j]
        starts = np.flatnonzero(np.r_[True,vals[1:]!=vals[:-1]])
        for s,t in zip(starts,np.r_[starts[1:],count]):
            if vals[s]!=v:
                used[ix[s:min(s+3,t)]]=True
    ids = np.flatnonzero(used)
    for it in range(40):
        if monotonic()>deadline-10:
            print("time budget d",d,flush=True)
            return
        sub = C[ids]
        ci,sj = np.nonzero(sub!=v)
        A = coo_matrix((np.ones(len(ci)),(sub[ci,sj],ci)),shape=(v,len(ids))).tocsc()
        B = hstack([A,eye(v,format="csc")],format="csc")
        sol = linprog(np.ones(B.shape[1]),A_ub=-B,b_ub=-weight,bounds=(0,None),
                      method="highs-ds",options={"time_limit":max(1,deadline-monotonic()-5)})
        if not sol.success:
            print("LP stopped:",sol.message,flush=True)
            return
        # The LP only proposes multipliers. Round them, repair every deficit
        # with singletons, and verify an integer inequality with no tolerances.
        den = 1<<20
        mult = np.ceil(np.maximum(sol.x[:len(ids)],0)*den).astype(np.int64)
        hit = np.zeros(v,dtype=np.int64)
        np.add.at(hit,sub[ci,sj],mult[ci])
        repair = np.maximum(0,den*weight-hit)
        numerator = int(mult.sum()+repair.sum())
        assert np.all(hit+repair>=weight*den)
        print("iteration",it,"columns",len(ids),"certified integer upper",numerator//den,
              "cover numerator",numerator,"denominator",den,flush=True)
        if numerator < den*16797:
            take = np.flatnonzero(mult)
            rows = sub[take]
            for row in rows:
                u = [int(i) for i in row if i!=v]
                assert all(adj[i]>>j&1 for k,i in enumerate(u) for j in u[k+1:])
                assert sum(mask[i].bit_count() for i in u)==13
            np.savez_compressed(wdir/f"cert{d}.npz",cliques=rows,
                                multipliers=mult[take],singletons=repair,den=den)
            print("EXACT optimum",d,16796,"nonzero cliques",len(take),
                  "singleton repairs",np.count_nonzero(repair),flush=True)
            return True
        price = np.r_[-sol.ineqlin.marginals,0.][C].sum(axis=1)
        ix = np.flatnonzero((~used)&(price>1+1e-8))
        if not len(ix):
            print("partition-clique relaxation stalled at",sol.fun,flush=True)
            return False
        k = min(700,len(ix))
        top = ix[np.argpartition(-price[ix],k-1)[:k]]
        extra = rng.choice(ix,size=min(900,len(ix)),replace=False)
        new = np.unique(np.r_[top,extra])
        used[new] = True
        ids = np.r_[ids,new]
'''
(wdir/"packing.py").write_text(src)
exec(src)
deadline = monotonic()+265
for d in (3,4,5,6):
    if monotonic()>deadline-35:
        break
    certificate(wdir,d,deadline)
```
