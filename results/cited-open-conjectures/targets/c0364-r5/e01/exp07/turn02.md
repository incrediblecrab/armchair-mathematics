```python
from pathlib import Path
from collections import Counter
import math
import time
import numpy as np

root = Path("/tmp/lr_middle_cut_6t7r61po")
assert (root / "33_d1.npz").is_file(), "The turn-1 data did not persist."

engine = r'''
import numpy as np

def stretch(blocks, d, G, V, K, p, scales):
    # Project out the independent internal interval variables. Each lower
    # bound must be <= every upper bound for the same integer variable.
    b = K @ p
    zero = ~V.any(axis=1)
    rows, bounds = [G[zero]], [b[zero]]
    for v in V.T:
        low, high = v == -1, v == 1
        rows.append((G[low,None,:] + G[None,high,:]).reshape(-1,G.shape[1]))
        bounds.append((b[low,None] + b[None,high]).ravel())
    A, B = np.vstack(rows), np.concatenate(bounds)
    ends = len(blocks) == 3
    if ends:
        assert tuple(blocks) == (1,3,1)
        groups = [[0,1,2], [4,5,6]]
        Z = A[:,3].copy()
    else:
        groups = [list(range(G.shape[1]))]
        Z = np.zeros(len(A), dtype=int)

    # Every remaining group has total d*M-z (z=0 for a single cut).
    # Subtract group minima, then remove inequalities true on the whole
    # product of simplices. These operations only prune the enumeration.
    maxsum = np.zeros(len(A), dtype=int)
    for group in groups:
        amin = A[:,group].min(axis=1)
        A[:,group] -= amin[:,None]
        B -= d*amin
        Z -= amin
        maxsum += A[:,group].max(axis=1)
    keep = d*(np.maximum(maxsum,Z) if ends else maxsum) > B
    A, B, Z = A[keep], B[keep], Z[keep]
    cols = sum(groups, [])
    normals, inv = np.unique(np.column_stack((A[:,cols],Z)), axis=0, return_inverse=True)
    tight = np.full(len(normals), 10**8, dtype=int)
    np.minimum.at(tight, inv.ravel(), B)
    B = tight
    A = np.zeros((len(normals),G.shape[1]), dtype=int)
    A[:,cols] = normals[:,:-1]
    Z = normals[:,-1]

    # Branch on the individually most restricted crossing entries first.
    # This is an ordering heuristic, not a feasibility test.
    def key(j):
        a = A[:,j]
        positive = a > 0
        if not positive.any():
            return (10**7,0)
        return (min((1000*B[positive])//a[positive]), -int(positive.sum()))
    pending = [list(g) for g in groups]
    order = sorted(cols, key=key)
    scales = np.asarray(scales, dtype=int)
    if ends:
        M = np.repeat(scales, d*scales+1)
        z = np.concatenate([np.arange(d*m+1) for m in scales])
    else:
        M, z = scales.copy(), np.zeros_like(scales)
    X = np.zeros((len(M),G.shape[1]),dtype=int)
    if ends:
        X[:,3] = z
    rem = np.tile((M*d-z)[:,None], (1,len(groups)))
    slack = M[:,None]*B - z[:,None]*Z
    for j in order:
        h = next(i for i,g in enumerate(pending) if j in g)
        pending[h].remove(j)
        mins = np.array([A[:,g].min(axis=1) if g else np.zeros(len(A),dtype=int)
                         for g in pending])
        coef = A[:,j] - mins[h]
        rhs = slack - rem @ mins
        lo = np.zeros(len(M),dtype=int) if pending[h] else rem[:,h].copy()
        hi = rem[:,h].copy()
        pos, neg, flat = coef > 0, coef < 0, coef == 0
        if pos.any():
            hi = np.minimum(hi,(rhs[:,pos]//coef[pos]).min(axis=1))
        if neg.any():
            lo = np.maximum(lo,(-((-rhs[:,neg])//coef[neg])).max(axis=1))
        if flat.any():
            hi[(rhs[:,flat] < 0).any(axis=1)] = -1
        lengths = np.maximum(0,hi-lo+1)
        ix = np.repeat(np.arange(len(M)), lengths)
        if not len(ix):
            return np.zeros(len(scales),dtype=int)
        x = lo[ix] + np.arange(len(ix)) - (np.cumsum(lengths)-lengths)[ix]
        M, X, rem = M[ix], X[ix], rem[ix]
        slack = slack[ix] - x[:,None]*A[:,j]
        X[:,j] = x
        rem[:,h] -= x
    assert (rem == 0).all() and (slack >= 0).all()

    # Count with the original, unprojected LR inequalities.
    rhs = M[:,None]*b - X @ G.T
    assert (rhs[:,zero] >= 0).all()
    ways = np.ones(len(M),dtype=np.int64)
    for v in V.T:
        length = 1 + rhs[:,v==1].min(axis=1) + rhs[:,v==-1].min(axis=1)
        assert (length >= 1).all()
        ways *= length
    ans = np.zeros(max(scales)+1,dtype=np.int64)
    np.add.at(ans,M,ways)
    return ans[scales]
'''
(root / "interval_engine.py").write_text(engine)
exec(engine)

def newton(values):
    row = list(map(int,values))
    ans = []
    while row:
        ans.append(row[0])
        row = [y-x for x,y in zip(row,row[1:])]
    while len(ans)>1 and ans[-1]==0:
        ans.pop()
    return tuple(ans)

start = time.monotonic()
for name in ("33_d1","23_d1","131_d1","33_d2","23_d2"):
    with np.load(root/(name+".npz")) as f:
        blocks = tuple(map(int,f["blocks"]))
        n, d = sum(blocks), int(f["deficit"])
        G,V,K,P,T,mixed,f2 = (f[k] for k in ("G","V","K","params","triples","mixed","f2"))
    D = math.comb(n-1,2)
    scales = np.arange(D+1)
    hist, facet_hist = Counter(), Counter()
    curves = []
    for i,p in enumerate(P):
        F = stretch(blocks,d,G,V,K,p,scales)
        assert F[:3].tolist() == [1,3,int(f2[i])], (name,i,F)
        coeffs = newton(F)
        hist[coeffs] += 1
        if mixed[i,0]:
            facet_hist[coeffs] += 1
        if coeffs not in ((1,2),(1,2,1)):
            for m in range(2,D+4):
                guess = sum(c*math.comb(m,j) for j,c in enumerate(coeffs) if j<=m)
                if guess not in (2*m+1,math.comb(m+2,2)):
                    actual = int(stretch(blocks,d,G,V,K,p,[m])[0])
                    print("COUNTEREXAMPLE TO RECHECK",name,T[i].tolist(),"cuts",p[:n-1].tolist(),
                          "M",m,"F(1)",int(F[1]),"F(M)",actual,"Newton",coeffs,flush=True)
                    assert actual == guess
                    break
        curves.append(F)
    np.save(root/(name+"_curves.npy"),np.asarray(curves))
    print(name,"M=0.."+str(D),"Newton histogram",dict(hist),
          "mixed slack zero",dict(facet_hist),"seconds",round(time.monotonic()-start,1),flush=True)
```
