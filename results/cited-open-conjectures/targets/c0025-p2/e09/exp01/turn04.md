```python
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
import random
import numpy as np

def ru():
    # Build ^2F4(2), not just its derived subgroup: the full group is
    # the point stabilizer in the degree-4060 action of simple Ru.
    n, h = 4060, 35942400
    N = n*h
    roots = set(product((-1,1), repeat=4))
    for k in (1,2):
        for I in combinations(range(4),k):
            for signs in product((-2,2),repeat=k):
                x = [0]*4
                for i,s in zip(I,signs): x[i] = s
                roots.add(tuple(x))
    R = sorted(roots)
    assert len(R)==48
    ix = {r:i for i,r in enumerate(R)}
    simple = [(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)]
    E = tuple(1<<j for j in range(52))
    def dot(x,y): return sum(a*b for a,b in zip(x,y))
    def plus(x,i,y): return tuple(a+i*b for a,b in zip(x,y))
    def act(m,x):
        r = 0
        while x:
            t = x & -x
            r ^= m[t.bit_length()-1]
            x ^= t
        return r
    def times(m,k): return tuple(act(m,v) for v in k)
    def rootgroup(i,sign):
        a = tuple(sign*t for t in simple[i])
        neg = tuple(-t for t in a)
        m = list(E)
        for j,r in enumerate(R):
            if r==neg:
                m[j] ^= E[48+i] ^ E[ix[a]]
                continue
            back = 0
            while plus(r,-back-1,a) in ix: back += 1
            step = 1
            while (s:=plus(r,step,a)) in ix:
                if comb(back+step,step)%2: m[j] ^= E[ix[s]]
                step += 1
        for j,b in enumerate(simple):
            if (2*dot(a,b)//dot(b,b))%2: m[48+j] ^= E[ix[a]]
        m = tuple(m)
        assert times(m,m)==E
        return m
    x = [rootgroup(i,1) for i in range(4)]
    w = [times(x[i],times(rootgroup(i,-1),x[i])) for i in range(4)]
    # Fixed positive subgroup of the inner B2 under the exceptional
    # graph map. Evaluate each word as well as the word with 2,3 swapped.
    pairs = [(E,E)]
    seen = {E:E}
    for a,b in pairs:
        for i in (1,2):
            c,d = times(a,x[i]),times(b,x[3-i])
            if c not in seen:
                seen[c] = d
                pairs.append((c,d))
            else: assert seen[c]==d
    u = [a for a,b in pairs if a==b and a!=E]
    assert len(pairs)==16 and len(u)==3
    w23 = times(w[1],w[2])
    mats = [times(x[0],x[3]),times(w[0],w[3]),times(w23,w23)] + u
    high = E[ix[(2,0,0,0)]]
    pts = [high]
    lookup = {high:0}
    gg = [[] for _ in mats]
    for v in pts:
        for g,m in zip(gg,mats):
            z = act(m,v)
            if z not in lookup:
                assert len(pts)<1755
                lookup[z] = len(pts)
                pts.append(z)
            g.append(lookup[z])
    assert len(pts)==1755
    gg = [np.array(g,dtype=np.uint16) for g in gg]
    e = np.arange(len(pts),dtype=np.uint16)
    rng = random.Random(4060)
    def power(p,k):
        r = e
        while k:
            if k&1: r = p[r]
            k //= 2
            if k: p = p[p]
        return r
    def order(p):
        a = p
        for k in range(1,81):
            if np.array_equal(a,e): return k
            a = p[a]
        raise ArithmeticError("unexpected Ree group element order")
    def orbs(gs):
        vis = np.zeros(len(gs[0]),dtype=bool)
        os = []
        while not np.all(vis):
            v = np.flatnonzero(~vis)[:1]
            vis[v] = True
            chunks = [v]
            while len(v):
                w = np.unique(np.concatenate([g[v] for g in gs]))
                v = w[~vis[w]]
                vis[v] = True
                chunks.append(v)
            os.append(np.concatenate(chunks))
        return sorted(os,key=len)
    # Locate L2(25) by its (2,3,13) generators. Only use the random
    # search to propose sets; compute the actual orbit sizes exactly.
    words = [a[b] for a in gg for b in gg]
    p = e
    reps = {2:{},3:{}}
    conj = []
    for _ in range(1200):
        for j in range(6): p = rng.choice(words)[p]
        conj.append((p,np.argsort(p).astype(np.uint16)))
        k = order(p)
        for d in (2,3):
            if k%d==0:
                v = power(p,k//d)
                reps[d][int(np.count_nonzero(v==e))] = v
    print("Ree point orbit",len(pts),"2/3 fixed-point counts",
          [sorted(reps[d]) for d in (2,3)],flush=True)
    inv = [np.argsort(g).astype(np.uint16) for g in gg]
    def setorbit(block):
        a = np.zeros(1755,dtype=np.uint8)
        a[block] = 1
        table = {np.packbits(a).tobytes():0}
        queue = list(table)
        perms = [[] for g in gg]
        for s in queue:
            row = np.unpackbits(np.frombuffer(s,dtype=np.uint8),count=1755)
            for i,g in enumerate(inv):
                b = np.packbits(row[g]).tobytes()
                if b not in table:
                    if len(queue)==2304: return None
                    table[b] = len(queue)
                    queue.append(b)
                perms[i].append(table[b])
        if len(queue)==2304:
            return [np.array(q,dtype=np.uint16) for q in perms]
    def getcosets():
        tried = set()
        for it in range(50000):
            a = rng.choice(list(reps[2].values()))
            b = rng.choice(list(reps[3].values()))
            g,gi = rng.choice(conj)
            b = gi[b[g]]
            if not np.array_equal(power(a[b],13),e): continue
            os = orbs([a,b])
            sig = tuple(map(len,os))
            if sig in tried or not all(7800%s==0 for s in sig): continue
            tried.add(sig)
            print("index-2304 search, candidate orbit lengths",sig,flush=True)
            for O in os:
                q = setorbit(O)
                if q is not None: return q
            for i,j in combinations(range(len(os)),2):
                if sig[i]==sig[j]:
                    q = setorbit(np.concatenate([os[i],os[j]]))
                    if q is not None: return q
        raise ArithmeticError("index-2304 search exhausted")
    other = getcosets()
    gs = [np.concatenate(([0],p+1,q+1756)).astype(np.uint16) for p,q in zip(gg,other)]
    I = np.arange(n,dtype=np.uint16)
    def orbit(gs,b):
        pts = [b]
        tr = {b:I}
        for v in pts:
            for g in gs:
                z = int(g[v])
                if z not in tr:
                    pts.append(z)
                    tr[z] = g[tr[v]]
        return pts,tr
    def stabilizer(gs,pts,tr):
        out = []
        inv = {}
        for _ in range(320):
            v,g = rng.choice(pts),rng.choice(gs)
            z = int(g[v])
            if z not in inv: inv[z] = np.argsort(tr[z]).astype(np.uint16)
            a = inv[z][g[tr[v]]]
            if np.any(a!=I):
                out.append(a)
                if len(out)==48: break
        return out
    def chain(gs,size):
        ts = []
        while size>1:
            if not gs: return None
            b = int(np.flatnonzero(gs[0]!=I)[0])
            pts,tr = orbit(gs,b)
            assert size%len(pts)==0
            size //= len(pts)
            ts.append(np.array(list(tr.values())))
            if size>1: gs = stabilizer(gs,pts,tr)
        return ts
    def compose(ts):
        a = I[None,:]
        for t in ts: a = a[:,t].reshape(-1,n)
        return a
    prob = {}
    for pt,subdegree in [(1,1755),(1756,2304)]:
        pts,tr = orbit(gs,pt)
        assert len(pts)==subdegree
        size = h//subdegree
        for _ in range(10):
            ts = chain(stabilizer(gs,pts,tr),size)
            if ts is not None: break
        else: raise ArithmeticError("stabilizer chain did not certify")
        lens = list(map(len,ts))
        assert prod(lens)==size
        k = min(range(len(ts)+1),key=lambda j:max(prod(lens[:j]),prod(lens[j:])))
        A,B = compose(ts[:k]),compose(ts[k:])
        if len(A)>len(B): A,B = B,A
        B = np.argsort(B,axis=1).astype(np.uint16)
        hist = np.zeros(n+1,dtype=np.int64)
        for a in A:
            hist += np.bincount(np.count_nonzero(B==a,axis=1),minlength=n+1)
        counts = {y:int(c) for y,c in enumerate(hist) if c}
        assert min(counts)>=2 and counts[n]==1 and sum(counts.values())==size
        print("Ru subdegree",subdegree,"pair stabilizer chain",lens,"hist",counts,flush=True)
        for y,c in counts.items():
            prob[y] = prob.get(y,Fraction())+Fraction(c,size*y*(y-1))
    prob[1] = 1-sum(y*p for y,p in prob.items())
    prob[0] = 1-sum(prob.values())
    assert all(p>=0 and (N*p).denominator==1 for p in prob.values())
    assert sum(y*y*p for y,p in prob.items())==3
    D = N*prob[0]
    print("Ru/^2F4(2) degree",n,"|G|",N,"D",D,"delta",prob[0],"325D-89|G|",325*D-89*N)
ru()
```
