```python
from pathlib import Path
from itertools import combinations, product
from collections import Counter
import numpy as np

work = Path("/tmp/ktt_rank8_8mte_upp")
orders = [(0,0), (0,1), (0,2), (1,1)]

def partitions(h, x):
    def part(hs, ds):
        return tuple(sum(int(d) for t,d in zip(hs,ds) if i<t) for i in range(8))
    a,b,c = (part(h[s],x[s]) for s in (slice(3),slice(3,5),slice(5,7)))
    k,rem = divmod(sum(a)+sum(b)+sum(c),8)
    assert rem == 0 and k >= c[0]
    return a,b,tuple(k-t for t in reversed(c))

def lr(a,b,v,M):
    a,b,v = [tuple(M*t for t in p) for p in (a,b,v)]
    assert sum(a)+sum(b)==sum(v) and all(t<=u for t,u in zip(a,v))
    n = len(b)
    cells = [(i,j) for i in range(8) for j in reversed(range(a[i],v[i]))]
    idx = {c:t for t,c in enumerate(cells)}
    top = [idx.get((i-1,j),-1) for i,j in cells]
    right = [idx.get((i,j+1),-1) for i,j in cells]
    maxletter = max(i+1 for i,t in enumerate(b) if t)
    hi = [maxletter - sum(a[r]<=j<v[r] for r in range(i+1,8)) for i,j in cells]
    word = [0]*len(cells)
    used = [0]*n
    def visit(t):
        if t==len(cells):
            return 1
        lo = word[top[t]]+1 if top[t]>=0 else 1
        up = min(hi[t],word[right[t]]) if right[t]>=0 else hi[t]
        count = 0
        for z in range(lo-1,up):
            if used[z]==b[z] or (z and used[z]==used[z-1]):
                continue
            used[z]+=1
            word[t]=z+1
            count+=visit(t+1)
            used[z]-=1
        return count
    return visit(0)

def det(a):
    a = [list(map(int,r)) for r in a]
    n = len(a)
    sign,prev = 1,1
    for j in range(n-1):
        p = next((p for p in range(j,n) if a[p][j]),None)
        if p is None:
            return 0
        if p!=j:
            a[p],a[j] = a[j],a[p]
            sign = -sign
        pivot = a[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                a[i][k] = (pivot*a[i][k]-a[i][j]*a[j][k])//prev
        prev = pivot
    return sign*a[-1][-1]

def minor(a,i,j):
    return [r[:j]+r[j+1:] for l,r in enumerate(a) if l!=i]

def facets(G):
    out = set()
    for ix in combinations(range(len(G)),6):
        w = G[list(ix)].tolist()
        u = np.array([(-1)**j*det([r[:j]+r[j+1:] for r in w]) for j in range(7)])
        if not u.any():
            continue
        ev = G@u
        if ev.max()==0:
            u,ev = -u,-ev
        if ev.min()>=0 and ev.max()>0:
            out.add(tuple(u//np.gcd.reduce(abs(u))))
    return out

masks = np.array(list(product(range(2),repeat=7)),dtype=np.int64)
eye = np.eye(7,dtype=np.int64)
for p,q in orders:
    data = np.load(work/f"case{p}{q}.npz")
    h,R,G,local = (data[key].astype(np.int64)
                   for key in ("heights","rows","generators","minimal"))
    R = np.vstack((R,eye))
    print("order",p,q,flush=True)
    for x in local:
        parts = partitions(h,x)
        print("local minimum",x.tolist(),"triple",parts,
              "LR counts M=1,2",[lr(*parts,M) for M in (1,2)],flush=True)

    # Certify that the finite-box generators span the ENTIRE real weak cone.
    assert (G@R.T>=0).all() and (G@h%8==0).all()
    F = facets(G)
    missing = F-set(map(tuple,R))
    print("ray-cone facets",len(F),"not input inequalities",len(missing),flush=True)
    if missing:
        print("missing",sorted(missing)[:5],flush=True)
        continue
    F = np.array(sorted(F),dtype=np.int64)
    assert (G@F.T>=0).all()

    # Every weak point lies in the cone of some independent seven generators.
    # Enumerate the half-open fundamental parallelepiped in the trace lattice.
    # In each basis, trim every positive coefficient to its fractional part,
    # or to 1 when integral. This preserves the set of positive slacks.
    reps = set()
    indices = Counter()
    for ix in combinations(range(len(G)),7):
        B = G[list(ix)]
        w = B.tolist()
        d = det(w)
        if d==0:
            continue
        D = abs(d)
        adj = np.array([[(-1)**(i+j)*det(minor(w,j,i)) for j in range(7)]
                        for i in range(7)],dtype=np.int64)*int(np.sign(d))
        assert np.array_equal(adj@B,D*eye)
        zero = (0,)*7
        seen,todo = {zero},[np.zeros(7,dtype=np.int64)]
        while todo:
            z = todo.pop()
            for u in (z+adj)%D:
                key = tuple(u)
                if key not in seen:
                    seen.add(key)
                    todo.append(u.copy())
        assert len(seen)==D
        nr = 0
        for s in seen:
            s = np.array(s)
            y = s@B
            assert (y%D==0).all()
            y //= D
            if y@h%8:
                continue
            nr += 1
            choices = masks[(masks[:,s>0]==0).all(1)]
            xs = y+choices@B
            xs = xs[(xs@R.T>0).all(1)]
            reps.update(map(tuple,xs))
        assert 8*nr==D
        indices[nr]+=1
    assert indices
    mins = []
    for x in sorted(reps,key=lambda v:(sum(v),v)):
        x = np.array(x)
        if not any(((x-y)@R.T>=0).all() for y in mins):
            mins.append(x)
    print("basis index histogram",sorted(indices.items()),"trimmed strict points",len(reps),
          "global height-one minima",[x.tolist() for x in mins],
          "same as box",set(map(tuple,mins))==set(map(tuple,local)),flush=True)
    for x in mins:
        if tuple(x) not in set(map(tuple,local)):
            parts = partitions(h,x)
            print("new minimum triple",parts,"H(1)",lr(*parts,1),flush=True)
```
