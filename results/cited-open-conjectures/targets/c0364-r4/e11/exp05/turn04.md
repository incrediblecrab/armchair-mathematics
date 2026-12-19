```python
import itertools as it
from collections import Counter
import numpy as np

horn = {1: []}
for n in range(2, 9):
    horn[n] = []
    for r in range(1, n):
        subs = list(it.combinations(range(n), r))
        t = np.array([[s[j]-j for j in reversed(range(r))] for s in subs], dtype=int)
        sz = t.sum(1)
        a,b,c = np.where(sz[:,None,None]+sz[None,:,None] == sz[None,None,:])
        val = {I:t[:,I].sum(1) for tri in horn[r] for I in tri}
        for I,J,K in horn[r]:
            ok = val[I][a]+val[J][b] >= val[K][c]
            a,b,c = a[ok],b[ok],c[ok]
        horn[n].extend((subs[i],subs[j],subs[k]) for i,j,k in zip(a,b,c))
assert len(horn[8]) == 8752

def make_rows(h):
    rows = set()
    for I,J,K in horn[8]:
        S = (I, J, tuple(7-i for i in K))
        counts = [sum(i<t for i in s) for s,hs in zip(S,(h[:3],h[3:5],h[5:])) for t in hs]
        v = 8*np.array(counts)-len(I)*h
        g = np.gcd.reduce(abs(v))
        assert g
        rows.add(tuple(v//g))
    keep = []
    for v in sorted(rows,key=lambda a:(sum(a),a)):
        if not any(all(i<=j for i,j in zip(u,v)) for u in keep):
            keep.append(v)
    return np.vstack((keep,np.eye(7,dtype=int)))

def parts(h,x):
    def f(h,d):
        return tuple(sum(int(v) for v,t in zip(d,h) if i<t) for i in range(8))
    a,b,c = (f(h[s],x[s]) for s in (slice(3),slice(3,5),slice(5,7)))
    k,rem = divmod(sum(a)+sum(b)+sum(c),8)
    assert not rem and k>=max(c)
    return a,b,tuple(k-t for t in c[::-1])

def lr(a,b,v,M):
    a,b,v = [tuple(M*i for i in P) for P in (a,b,v)]
    assert sum(a)+sum(b)==sum(v) and all(t<=u for t,u in zip(a,v))
    cells = [(r,j) for r in range(8) for j in reversed(range(a[r],v[r]))]
    idx = {c:t for t,c in enumerate(cells)}
    top = [idx.get((r-1,j),-1) for r,j in cells]
    right = [idx.get((r,j+1),-1) for r,j in cells]
    n = max(i+1 for i,c in enumerate(b) if c)
    hi = [n-sum(a[s]<=j<v[s] for s in range(r+1,8)) for r,j in cells]
    word,used = [0]*len(cells),[0]*n
    def visit(t):
        if t==len(cells):
            return 1
        lo = word[top[t]]+1 if top[t]>=0 else 1
        up = min(hi[t],word[right[t]]) if right[t]>=0 else hi[t]
        count = 0
        for z in range(lo-1,up):
            if used[z]>=b[z] or (z and used[z]>=used[z-1]):
                continue
            used[z]+=1
            word[t]=z+1
            count+=visit(t+1)
            used[z]-=1
        return count
    return visit(0)

def det(w):
    a = [r[:] for r in w]
    sign,prev = 1,1
    for j in range(len(a)-1):
        p = next((p for p in range(j,len(a)) if a[p][j]),None)
        if p is None:
            return 0
        if p!=j:
            a[p],a[j] = a[j],a[p]
            sign = -sign
        pivot = a[j][j]
        for i in range(j+1,len(a)):
            for k in range(j+1,len(a)):
                a[i][k] = (pivot*a[i][k]-a[i][j]*a[j][k])//prev
        prev = pivot
    return sign*a[-1][-1]

orders = [(0,0),(0,1),(0,2),(1,1)]
drops = [(2,5),(3,5),(3,6)]
locals_ = [
    [(2,1,2,2,2,2,2),(2,2,1,2,3,2,3)],
    [(2,2,1,2,2,2,2)],
    [(1,2,1,2,2,2,2)],
    [(1,2,1,2,2,2,2),(2,2,2,2,2,2,2)]]
masks = np.array(list(it.product((0,1),repeat=7)),dtype=int)
eye = np.eye(7,dtype=int)
for (p,q),local in zip(orders,locals_):
    h = np.array((2,4,6)+drops[p]+drops[q])
    R = make_rows(h)
    print("order",p,q,flush=True)
    for x in local:
        P = parts(h,x)
        print("minimum",x,"partitions",P,"H1",lr(*P,1),flush=True)

    # Find candidate generators in a box; accept them only if every facet
    # of their full-dimensional cone is a valid original inequality.
    for side in (3,5,8):
        shape = (side,)*7
        grid = np.indices(shape,dtype=np.int16).reshape(7,-1).T
        ids = np.flatnonzero(grid@h.astype(np.int16)%8==0)
        for chunk in np.array_split(R.astype(np.int16),10):
            ids = ids[(grid[ids]@chunk.T>=0).all(1)]
        weak = np.zeros(shape,dtype=bool)
        weak.flat[ids] = True
        todo = weak.copy()
        todo.flat[0] = False
        gs = []
        for i in ids[np.argsort(grid[ids].sum(1),kind="stable")]:
            if todo.flat[i]:
                u = tuple(map(int,grid[i]))
                gs.append(u)
                dst = tuple(slice(t,side) for t in u)
                src = tuple(slice(0,side-t) for t in u)
                todo[dst] &= ~weak[src]
        G = np.array(gs,dtype=int)
        cof,facets = {},set()
        for ix in it.combinations(range(len(gs)),6):
            w = [list(gs[i]) for i in ix]
            u = np.array([(-1)**j*det([r[:j]+r[j+1:] for r in w]) for j in range(7)])
            cof[ix] = u
            ev = G@u
            if ev.max()==0:
                u,ev = -u,-ev
            if ev.min()>=0 and ev.max()>0:
                facets.add(tuple(u//np.gcd.reduce(abs(u))))
        if facets and facets.issubset(set(map(tuple,R))):
            break
    else:
        raise RuntimeError("ray cone not certified")
    print("generators",gs,"facets",len(facets),flush=True)

    F = np.array(sorted(facets),dtype=int)
    reps,indices = set(),Counter()
    for ix in it.combinations(range(len(G)),7):
        B = G[list(ix)]
        adj = np.column_stack([(-1)**i*cof[ix[:i]+ix[i+1:]] for i in range(7)])
        d = int(B[0]@adj[:,0])
        if not d:
            continue
        D = abs(d)
        adj *= 1 if d>0 else -1
        assert np.array_equal(adj@B,D*eye)
        residues = {(0,)*7}
        todo = [np.zeros(7,dtype=int)]
        while todo:
            z = todo.pop()
            for u in (z+adj)%D:
                key = tuple(u)
                if key not in residues:
                    residues.add(key)
                    todo.append(u.copy())
        assert len(residues)==D
        nr = 0
        for z in residues:
            s = np.array(z)
            y = s@B
            assert not (y%D).any()
            y //= D
            if y@h%8:
                continue
            nr += 1
            # Keep zero coefficients zero, trim positive coefficients to (0,1].
            xs = y+masks[(masks[:,s>0]==0).all(1)]@B
            xs = xs[(xs@F.T>0).all(1)]
            reps.update(map(tuple,xs))
        assert 8*nr==D
        indices[nr]+=1
    assert indices
    mins = []
    for x in sorted(reps,key=lambda v:(sum(v),v)):
        x = np.array(x)
        if not any(((x-y)@F.T>=0).all() for y in mins):
            mins.append(x)
    print("basis indices",sorted(indices.items()),"trimmed strict points",len(reps),
          "global minima",[x.tolist() for x in mins],
          "agree with box",set(map(tuple,mins))==set(local),flush=True)
    for x in mins:
        if tuple(x) not in local:
            P = parts(h,x)
            print("new minimum",P,"H1",lr(*P,1),flush=True)
```
