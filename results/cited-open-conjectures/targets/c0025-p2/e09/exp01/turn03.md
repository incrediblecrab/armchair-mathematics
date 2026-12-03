```python
from fractions import Fraction
from itertools import product
from math import prod
import random
import numpy as np

def suz():
    # The Suzuki graph has parameters (1782,416,100,96). Its point
    # stabilizer is G2(4); the other two stabilizers inside G2(4) are
    # J2 and a maximal parabolic. Distinguish the two parabolics below.
    N, H, n = 448345497600, 251596800, 1782
    assert H*n == N
    rng = random.Random(1782)
    F = range(4)
    mul = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]],dtype=np.uint8)
    points = [t for t in product(F,repeat=6) if next((a for a in t if a),0)==1]
    X = np.array(points,dtype=np.uint8)
    assert len(X)==1365
    scale = np.array([4**i for i in range(6)],dtype=np.int32)
    lookup = np.full(4096,-1,dtype=np.int16)
    for t in [1,2,3]:
        lookup[mul[t,X]@scale] = np.arange(1365)
    e = np.arange(1365,dtype=np.uint16)
    gs = []
    def add(Y):
        p = lookup[Y@scale]
        assert np.array_equal(np.sort(p),e)
        gs.append(p.astype(np.uint16))
    # Split-octonion model: coordinates u1,u2,u3,v1,v2,v3 of
    # trace-zero Zorn matrices modulo the scalar identity.
    for t in (1,2):
        for i,j in [(0,1),(1,2),(2,0)]:
            Y = X.copy()
            Y[:,i] ^= mul[t,X[:,j]]
            Y[:,j+3] ^= mul[t,X[:,i+3]]
            add(Y)
        Y = X.copy()
        Y[:,0] ^= mul[mul[t,t],X[:,3]]
        Y[:,4] ^= mul[t,X[:,2]]
        Y[:,5] ^= mul[t,X[:,1]]
        add(Y)
    add(X[:,[3,4,5,0,1,2]])

    def setorbit(s,gg,limit):
        s = tuple(sorted(s))
        keys = [s]
        idx = {s:0}
        perms = [[] for _ in gg]
        for k in keys:
            v = np.array(k,dtype=np.uint16)
            for i,g in enumerate(gg):
                w = tuple(np.sort(g[v]).tolist())
                if w not in idx:
                    if len(keys)==limit:
                        return None,None
                    idx[w] = len(keys)
                    keys.append(w)
                perms[i].append(idx[w])
        return keys,[np.array(p,dtype=np.uint16) for p in perms]
    # The image of a long root element spans one line of the hexagon.
    L = [lookup[i*scale[0]+j*scale[4]] for i,j in [(1,k) for k in F]+[(0,1)]]
    lines,gl = setorbit(L,gs,1365)
    assert lines is not None and len(lines)==1365
    print("G2(4) hexagon:",len(X),"points,",len(lines),"lines",flush=True)
    def orbs(gg):
        visited = np.zeros(len(gg[0]),dtype=bool)
        ret = []
        while not np.all(visited):
            u = np.flatnonzero(~visited)[:1]
            chunks = [u]
            visited[u]=True
            while len(u):
                v = np.unique(np.concatenate([g[u] for g in gg]))
                u = v[~visited[v]]
                visited[u] = True
                chunks.append(u)
            ret.append(np.concatenate(chunks))
        return ret
    # Random search only finds generators. Index and orbit sizes below
    # certify the exact subgroup, independently of how long the search took.
    reps = {2:{},3:{}}
    walk = e
    conj = []
    gen2 = [gs[i][gs[j]] for i in range(len(gs)) for j in range(len(gs))]
    def inventory(p):
        a = e
        for o in range(1,65):
            a = p[a]
            if np.array_equal(a,e):
                break
        else:
            raise ArithmeticError("unexpected order")
        for d in (2,3):
            if o%d: continue
            b = e
            for _ in range(o//d):
                b = p[b]
            reps[d].setdefault(int(np.count_nonzero(b==e)),b)
    for i in range(1600):
        for _ in range(4):
            walk = rng.choice(gen2)[walk]
        conj.append((walk,np.argsort(walk).astype(np.uint16)))
        inventory(walk)
    for p in gs: inventory(p)
    print("Order-2/3 representatives by fixed points:",{k:sorted(v) for k,v in reps.items()},flush=True)
    def search():
        # Keep the words implicitly as the simultaneous actions on lines
        # and points by computing the line action only for a successful pair.
        for it in range(40000):
            a = rng.choice(list(reps[2].values()))
            b = rng.choice(list(reps[3].values()))
            g,gi = rng.choice(conj)
            b = gi[b[g]]
            p = a[b]
            p2 = p[p]
            p4 = p2[p2]
            if not np.array_equal(p4[p2[p]],e): continue
            os = orbs([a,b])
            if not all(len(s)>=100 and 604800%len(s)==0 for s in os): continue
            for s in sorted(os,key=len):
                keys,g416 = setorbit(s,gs,416)
                if keys is not None and len(keys)==416:
                    return a,b,os,g416
        raise ArithmeticError("no index-416 stabilizer found")
    a,b,op,g416 = search()
    lineidx = {s:i for i,s in enumerate(lines)}
    larr = np.array(lines)
    def onlines(p):
        return np.array([lineidx[tuple(row)] for row in np.sort(p[larr],axis=1)],dtype=np.uint16)
    ol = orbs([onlines(a),onlines(b)])
    print("J2 orbits on hexagon points and lines:",sorted(map(len,op)),sorted(map(len,ol)),flush=True)
    def permits315(os):
        vals = {0}
        for s in os: vals |= {v+len(s) for v in vals}
        return 315 in vals
    # A vertex adjacent to the center has 416-1-100=315 neighbors
    # in the outside suborbit. They form a J2-invariant subset.
    choices = [(s,g) for s,g,os in [('points',gs,op),('lines',gl,ol)] if permits315(os)]
    assert choices
    for name,g1365 in choices:
        gg = [np.concatenate(([0],u+1,v+417)).astype(np.uint16) for u,v in zip(g416,g1365)]
        E = np.arange(n,dtype=np.uint16)
        def orbit(gg,b):
            pts = [b]
            tr = {b:E}
            for y in pts:
                for g in gg:
                    z = int(g[y])
                    if z not in tr:
                        pts.append(z)
                        tr[z] = g[tr[y]]
            return pts,tr
        def stabilizer(gg,pts,tr):
            out = []
            inv = {}
            for _ in range(250):
                g,y = rng.choice(gg),rng.choice(pts)
                z = int(g[y])
                if z not in inv: inv[z] = np.argsort(tr[z]).astype(np.uint16)
                s = inv[z][g[tr[y]]]
                if not np.array_equal(s,E):
                    out.append(s)
                    if len(out)==45: break
            return out
        def chain(gg,order):
            ts = []
            while order>1:
                if not gg: return None
                pt = int(np.flatnonzero(E!=gg[0])[0])
                pts,tr = orbit(gg,pt)
                assert order%len(pts)==0
                order //= len(pts)
                ts.append(np.array(list(tr.values())))
                if order>1: gg = stabilizer(gg,pts,tr)
            return ts
        def compose(ts):
            m = E[None,:]
            for t in ts: m = m[:,t].reshape(-1,n)
            return m
        prob = {}
        for pt in (1,417):
            pts,tr = orbit(gg,pt)
            order = H//len(pts)
            for _ in range(10):
                ts = chain(stabilizer(gg,pts,tr),order)
                if ts is not None: break
            else: raise ArithmeticError("chain did not certify")
            lens = list(map(len,ts))
            assert len(pts) in (416,1365) and prod(lens)==order
            k = min(range(len(ts)+1),key=lambda j:max(prod(lens[:j]),prod(lens[j:])))
            A,B = compose(ts[:k]),compose(ts[k:])
            if len(A)>len(B): A,B = B,A
            B = np.argsort(B,axis=1).astype(np.uint16)
            hist = np.zeros(n+1,dtype=np.int64)
            for a0 in A:
                hist += np.bincount(np.count_nonzero(B==a0,axis=1),minlength=n+1)
            counts = {y:int(c) for y,c in enumerate(hist) if c}
            assert min(counts)>=2 and counts[n]==1 and sum(counts.values())==order
            print(name,"subdegree",len(pts),"chain",lens,"hist",counts,flush=True)
            for y,c in counts.items():
                prob[y] = prob.get(y,Fraction())+Fraction(c,order*y*(y-1))
        prob[1] = 1-sum(y*p for y,p in prob.items())
        prob[0] = 1-sum(prob.values())
        print(name,"delta",prob[0],"D",N*prob[0],"gap",325*N*prob[0]-89*N,
              "global fixed-point counts integral",all(p>=0 and (p*N).denominator==1 for p in prob.values()),
              "unique allowed parabolic",len(choices)==1,flush=True)
suz()
```
