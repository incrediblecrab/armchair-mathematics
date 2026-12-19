```python
from itertools import combinations, permutations, product
from fractions import Fraction
from math import lcm
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Extract a fixed, reproducible two-stage certificate: for each possible
# rejecting cut of the first profile, name a backup profile that must work.
E = list(combinations(range(6), 2))
I = np.array([[int(v in e) for e in E] for v in range(6)])
cuts = np.array(list(product(range(3), repeat=6)))
A, B, R = (cuts == 1), (cuts == 2), (cuts == 0)
sgn = B.astype(int)-A
cost = np.stack([B[:,i].astype(int)*(~A[:,j])+B[:,j].astype(int)*(~A[:,i])
                 for i,j in E], axis=1)
C = list(map(tuple, cost.tolist()))
CS = np.sort(cost, axis=1)
def run(k, wmin, first, shapes):
    base = [tuple(int(h==j) for h in range(15))+(-1,0) for j in range(15)]
    base += [(-1,)*15+(k+5,-k), (0,)*15+(-1,-wmin)]
    base += [tuple(map(int,I[i]-I[i+1]))+(0,0) for i in range(5)]
    stats = Counter()
    cache = {}
    def incompatible(rows):
        key = tuple(sorted(set(rows)))
        if key in cache: return cache[key]
        H=np.array(base+list(key),dtype=np.int64)
        M=np.column_stack((H[:,:-1],-np.ones(len(H))))
        z=linprog([0]*16+[1],A_ub=M,b_ub=H[:,-1],bounds=(0,None),method="highs")
        assert z.success
        bad = z.fun>1e-8
        if bad:
            ix=np.flatnonzero(-z.ineqlin.marginals>1e-10)
            lam=[Fraction(float(-z.ineqlin.marginals[j])).limit_denominator(10**7) for j in ix]
            den=lcm(*(v.denominator for v in lam))
            weights=[int(v*den) for v in lam]
            cert=[sum(t*int(H[i,j]) for i,t in zip(ix,weights)) for j in range(17)]
            assert min(weights)>=0 and min(cert[:-1])>=0 and cert[-1]<0
            stats["exact infeasibilities"]+=1
        cache[key]=bad
        return bad

    maxc=[0]+[max(c for c in range(1,r+1)
              if (c-1)*(r-c+1)+(c-1)*(c-2)//2<=9-k) for r in range(1,7)]
    hbound=np.array(maxc)[R.sum(axis=1)]
    def cutrows(d):
        ss=sgn@d
        hb=np.where(B.any(axis=1),hbound,np.minimum(hbound,R@(np.array(d)%2)))
        rhs=ss+hb-2
        slope=CS[:,:k+5].sum(axis=1)-ss
        possible=np.flatnonzero((slope<0)|(slope*wmin+k*CS[:,k+5]<=rhs))
        out={}
        for u in possible:
            row=C[u]+(-int(ss[u]),int(rhs[u]))
            if not incompatible([row]):
                out.setdefault(row,[]).append(''.join(map(str,cuts[u])))
        return out
    ds = sorted(set(d for shape in shapes for d in permutations(shape)))
    root=cutrows(first)
    rootlist=sorted(root, key=lambda a:root[a][0])
    options={d:cutrows(d) for d in ds}
    coverage={}
    for d in ds:
        mask=sum(1<<j for j,r in enumerate(rootlist)
                 if all(incompatible([r,s]) for s in options[d]))
        if mask: coverage[d]=mask
    # Minimum number of distinct backup profiles among those screened;
    # then minimize the total number of their surviving single-cut rows.
    best={0:(0,0,())}
    for d,mask in sorted(coverage.items()):
        for old,(n,w,path) in list(best.items()):
            val=(n+1,w+len(options[d]),path+(d,))
            new=old|mask
            if new not in best or val<best[new]:
                best[new]=val
    chosen=best[(1<<len(rootlist))-1][2]
    print("k",k,"root profile",first,"chosen backups",chosen,flush=True)
    for j,r in enumerate(rootlist):
        backup=next(d for d in chosen if coverage[d] & (1<<j))
        print("cut strings",root[r],"s",-r[-2],"rhs",r[-1],
              "backup",''.join(map(str,backup)),"single-cut rows",len(options[backup]),flush=True)
    print("checked",len(cache),"distinct LPs:",dict(stats),flush=True)

run(6,4,(2,2,2,2,2,2),[(1,2,2,2,2,3)])
run(5,8,(1,1,2,2,2,2),[(1,1,2,2,2,2),(0,2,2,2,2,2),(1,1,1,2,2,3)])
```
