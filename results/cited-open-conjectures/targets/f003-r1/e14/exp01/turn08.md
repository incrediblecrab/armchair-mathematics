```python
from pathlib import Path
from tempfile import NamedTemporaryFile
from collections import Counter
import numpy as np
from pysat.solvers import Solver

path = Path.cwd() / "fi23-fusion-iyyee4z4.npz"
if not path.is_file():
    print("Turn 7 dataset not retained; must reconstruct the four S12 actions before solving.")
else:
    with np.load(path, allow_pickle=False) as f:
        S,H,reps,oid,starts,eq,checks = [f[k] for k in
            ("S","H","reps","oid","starts","eq","checks")]
        triad = int(f["triad"].item())
        internal = dict(map(tuple, f["internal"].tolist()))
    A = S[3]
    d = S.shape[1]
    ix = np.arange(d, dtype=np.int32)
    R = len(reps)
    widths = np.diff(starts)
    # M[x,k] is the image of x when template k is chosen on its H-orbit.
    M = np.full((d, int(max(widths))), -1, np.int32)
    for j,r in enumerate(reps):
        w = int(widths[j])
        M[r,:w] = eq[starts[j]:starts[j+1]]
        cur = np.array([r],np.int32)
        while len(cur):
            ends = H[:,cur].ravel()
            edges = np.flatnonzero(M[ends,0]<0)
            nxt,first = np.unique(ends[edges],return_index=True)
            picked = edges[first]
            if len(nxt):
                g = picked//len(cur)
                M[nxt,:w] = H[g[:,None],M[cur[picked%len(cur)],:w]]
            cur = nxt
        pts = ix[oid==j]
        assert np.all(M[pts,:w]>=0)
        assert np.all(np.diff(np.sort(M[pts,:w],axis=1),axis=1)!=0)
    def var(x,k):
        return 1+int(starts[oid[x]])+int(k)
    def choices(x):
        return range(int(widths[oid[x]]))
    def implies_image(ante,x,y):
        ks = np.flatnonzero(M[x]==y)
        assert len(ks)<=1
        return [-v for v in ante] + ([var(x,ks[0])] if len(ks) else [])

    clauses = []
    for r in reps:
        vs = [var(r,k) for k in choices(r)]
        clauses.append(vs)
        clauses.extend([-v,-w] for i,v in enumerate(vs) for w in vs[i+1:])
        for k in choices(r):
            clauses.append(implies_image([var(r,k)],M[r,k],r))
    clauses.extend([implies_image([],triad,triad),
                    implies_image([],internal[24],int(A[triad]))])
    # t A t = A t A at each representative of a subgroup centralizing A,t.
    for x in checks:
        ax = A[x]
        for k in choices(x):
            z = A[M[x,k]]
            for l in choices(ax):
                clauses.append(implies_image([var(x,k),var(ax,l)], z, A[M[ax,l]]))
    print("SAT variables, clauses:",int(starts[-1]),len(clauses))

    def tree(gens,base):
        parent = np.full(d,-1,np.int32)
        step = np.full(d,-1,np.int8)
        cur = np.array([base],np.int32)
        parent[base]=base
        while len(cur):
            ends = gens[:,cur].ravel()
            edges = np.flatnonzero(parent[ends]<0)
            nxt,first = np.unique(ends[edges],return_index=True)
            picked = edges[first]
            parent[nxt] = cur[picked%len(cur)]
            step[nxt] = picked//len(cur)
            cur = nxt
        return parent,step

    stats=Counter()
    survivors=[]
    with Solver(bootstrap_with=clauses) as sat:
        while sat.solve():
            model = set(sat.get_model())
            ks = np.array([next(k for k in choices(r) if var(r,k) in model)
                           for r in reps],np.int32)
            sat.add_clause([-var(r,k) for r,k in zip(reps,ks)])
            stats["braid models"]+=1
            t=M[ix,ks[oid]]
            assert np.array_equal(t[t],ix) and np.array_equal(t[A[t]],A[t[A]])
            if np.count_nonzero(t==ix)!=3511: continue
            stats["correct fixed count"]+=1
            gens=np.vstack((S,t))
            base=internal[3]
            parent,step=tree(gens,base)
            if np.min(parent)<0: continue
            stats["transitive"]+=1
            # Necessary conjugacy conditions using actual permutations, not
            # order/fixed-point signatures. Never discard the true action:
            # in it every word sending base to q conjugates S[0] to T_q.
            memo={base:S[0]}
            def tq(q):
                q=int(q)
                if q not in memo:
                    g=gens[step[q]]
                    memo[q]=g[tq(parent[q])[g]]
                return memo[q]
            if not np.array_equal(tq(triad),t): continue
            for r in reps:
                u=tq(r)
                if not np.array_equal(t[u[t]],tq(t[r])): break
                v=t[u]
                if r==triad:
                    if not np.array_equal(v,ix): break
                elif t[r]==r:
                    if not np.array_equal(v[v],ix) or np.array_equal(v,ix): break
                else:
                    if not np.array_equal(v[v[v]],ix) or np.array_equal(v,ix): break
            else:
                stats["Fischer checks passed"]+=1
                survivors.append(t.copy())
    print("Exact filtering counts:",dict(stats))
    assert survivors
    # The orientation flip on the matching orbit centralizes S12 and fixes
    # the anchors. Construct it from the two oriented base matchings.
    m0=66+5775
    match=(ix>=m0)&(ix<m0+20790)
    adj=[0,1,3,2,4,5,6,7,8,9,10,11]
    # Swap the first two matched pairs: (0 2)(1 3).
    q=m0
    for i in [0,1,0,1,2,1]: q=int(S[i,q])
    assert q!=m0
    flip=ix.copy()
    flip[match]=-1
    flip[m0]=q
    cur=np.array([m0],np.int32)
    while len(cur):
        ends=S[:,cur].ravel()
        edges=np.flatnonzero(flip[ends]<0)
        nxt,first=np.unique(ends[edges],return_index=True)
        picked=edges[first]
        flip[nxt]=S[picked//len(cur),flip[cur[picked%len(cur)]]]
        cur=nxt
    assert np.min(flip)>=0 and np.array_equal(flip[flip],ix)
    assert all(np.array_equal(g[flip],flip[g]) for g in S)
    remain=set(range(len(survivors))); inequivalent=[]
    while remain:
        j=min(remain); t=survivors[j]
        partner=flip[t[flip]]
        same={k for k in remain if np.array_equal(survivors[k],t)
              or np.array_equal(survivors[k],partner)}
        inequivalent.append(j); remain-=same
    print("Models modulo matching orientation flip:",len(inequivalent))
    with NamedTemporaryFile(prefix="fi23-action-",suffix=".npz",
                            dir=Path.cwd(),delete=False) as out:
        np.savez_compressed(out,S=S,T=np.stack([survivors[j] for j in inequivalent]),
                            triad=triad,internal=np.array(sorted(internal.items())))
        print("Permutation actions for ambient fusion:",out.name)
```
