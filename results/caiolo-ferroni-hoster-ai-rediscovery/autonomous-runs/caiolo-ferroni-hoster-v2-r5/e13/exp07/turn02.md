```python
from itertools import combinations
from math import comb
import numpy as np
import sympy as sp

t = sp.symbols("t")

def solve(p, star=False, missing=False):
    name = ("K5-12 pair" if missing else "K5 pair", "star" if star else "matching", p)
    local = [e for e in combinations(range(5), 2) if not (missing and e == (0,1))]
    links = [(0 if star else i, 5+i) for i in range(p)]
    edges = local + [(a+5,b+5) for a,b in local] + links
    b = len(local)
    s = 1 << b
    n = len(edges)
    N = 1 << n
    E = N-1
    V = range(32)
    card = np.array([m.bit_count() for m in range(s)], dtype=np.uint8)
    lcard = card[:1<<p]
    a = np.arange(s)
    vc = [v.bit_count() for v in V]
    inside = [sum(1<<i for i,(u,w) in enumerate(local) if v>>u&1 and v>>w&1) for v in V]
    inc = [card[a & m] for m in inside]
    cap = [max(0,2*q-3) for q in vc]
    ok = np.logical_and.reduce([c <= z for c,z in zip(inc,cap)])
    indep = np.broadcast_to(ok[:,None] & ok[None,:], (1<<p,s,s)).copy()
    for u in V:
        for v in V:
            if not u or not v:
                continue
            em = sum(1<<i for i,(i0,i1) in enumerate(links)
                     if u>>i0&1 and v>>(i1-5)&1)
            limit = 2*(vc[u]+vc[v])-3
            if cap[u]+cap[v]+em.bit_count() <= limit:
                continue
            counts = inc[v][:,None]+inc[u][None,:]
            for L in range(1<<p):
                left = limit-(L&em).bit_count()
                if left < cap[u]+cap[v]:
                    indep[L] &= counts <= left
    pop = (lcard[:,None,None]+card[None,:,None]+card[None,None,:]).ravel()
    rigid = np.where(indep.ravel(), pop, 0).astype(np.uint8)
    del indep
    for i in range(n):
        slab = rigid.reshape(-1,2,1<<i)
        np.maximum(slab[:,1],slab[:,0],out=slab[:,1])
    del slab

    def partition(m):
        q = list(range(5))
        for i,(u,v) in enumerate(local):
            if m>>i&1:
                x,y = q[u],q[v]
                q = [x if z == y else z for z in q]
        return tuple(min(j for j in range(5) if q[j]==z) for z in q)
    parts = [partition(m) for m in range(s)]
    types = sorted(set(parts))
    ti = np.array([types.index(q) for q in parts])
    tab = np.empty((1<<p,len(types),len(types)), dtype=np.uint8)
    for i,A in enumerate(types):
        for j,B in enumerate(types):
            for L in range(1<<p):
                q = list(A)+[5+z for z in B]
                for z,(u,v) in enumerate(links):
                    if L>>z&1:
                        x,y = q[u],q[v]
                        q = [x if w==y else w for w in q]
                tab[L,j,i] = 10-len(set(q))
    g = tab[:,ti[:,None],ti[None,:]].ravel()
    h = np.minimum(rigid,g+p)
    del rigid,g
    assert h[E] == 9+p
    ei = {e:i for i,e in enumerate(edges)}
    def swaps(I):
        I = list(I)
        return [[(I[i],I[i+1])] for i in range(len(I)-1)]
    if star:
        generators = swaps(range(1,5))+swaps(range(5,5+p))+swaps(range(5+p,10))
    else:
        generators = [[(i,i+1),(5+i,6+i)] for i in range(p-1)]
        generators += swaps(range(p,5))+swaps(range(5+p,10))
        generators += [[(i,i+5) for i in range(5)]]
    maps = []
    for trans in generators:
        pi = list(range(10))
        for i,j in trans:
            pi[i],pi[j] = pi[j],pi[i]
        bits = [1<<ei[tuple(sorted((pi[i],pi[j])))] for i,j in edges]
        def lookup(bits):
            out = [0]
            for bit in bits:
                out += [x|bit for x in out]
            return np.array(out, np.int32)
        maps.append((lookup(bits[:b]),lookup(bits[b:2*b]),lookup(bits[2*b:])))

    def evaluate(rank, dual):
        r = int(rank[E])
        flat = np.ones(N,bool)
        cyc = np.zeros(N,np.int32)
        for i in range(n):
            bit = 1<<i
            z = rank.reshape(-1,2,bit)
            same = z[:,1] == z[:,0]
            flat.reshape(-1,2,bit)[:,0] &= ~same
            cyc.reshape(-1,2,bit)[:,1] |= same.astype(np.int32)*bit
        flats = np.flatnonzero(flat).astype(np.int32)
        del flat
        assert flats[0]==0 and flats[-1]==E
        cores = cyc[flats]
        del cyc
        C = np.unique(cores)
        assert np.all(np.isin(C,flats))
        permids = []
        for l0,l1,l2 in maps:
            dest = l0[C&(s-1)]|l1[(C>>b)&(s-1)]|l2[C>>(2*b)]
            ids = np.searchsorted(C,dest)
            assert np.array_equal(C[ids],dest)
            permids.append(ids)
        canon = np.arange(len(C),dtype=np.int32)
        while True:
            new = canon.copy()
            for ids in permids:
                np.minimum(new,canon[ids],out=new)
            if np.array_equal(canon,new):
                break
            canon = new
        reps, short = np.unique(canon,return_inverse=True)
        CR = C[reps]
        # Every flat is its cyclic core plus j coloops.  A core orbit and j
        # therefore determine the entire lower interval, not just its rank.
        orbit = np.zeros(N,np.int32)
        orbit[C] = short
        jflat = rank[flats]-rank[cores]
        assert np.array_equal(jflat,pop[flats]-pop[cores])
        code = orbit[cores]*(r+1)+jflat
        del orbit,cores
        active = np.unique(code)
        tags = np.zeros(N,np.int32)
        tags[flats] = code+1  # zero marks nonflats
        print(name,"dual" if dual else "lift","rank",r,"flats",len(flats),
              "cyclic flats/orbits",len(C),len(CR),"types",len(active),flush=True)
        del flats,code,C,canon,short,permids
        subs = []
        for m in range(s):
            z = [0]
            for i in range(b):
                if m>>i&1:
                    z += [v|(1<<i) for v in z]
            subs.append(np.array(z,np.int32))
        base = []
        for m in map(int,CR):
            ab = (subs[(m>>b)&(s-1)][:,None]<<b) | subs[m&(s-1)]
            cnt = np.zeros((r+1)*len(CR)+1,np.int64)
            for L in subs[m>>(2*b)]:
                q = tags[ab | (int(L)<<(2*b))]
                counts = np.bincount(q.ravel())
                cnt[:len(counts)] += counts
            base.append([(int(z)-1,int(cnt[z])) for z in np.flatnonzero(cnt) if z])
        del tags
        def rk(c):
            ci,j = divmod(int(c),r+1)
            return int(rank[CR[ci]])+j
        F = {}
        mob = {}
        total = None
        for c in sorted(map(int,active), key=rk):
            ci,j = divmod(c,r+1)
            d = rk(c)
            if not d:
                F[c] = [1]
                mob[c] = 1
                continue
            grouped = [[0]*(q+1) for q in range(d)]
            mu = 0
            for typ,count in base[ci]:
                for v in range(j+1):
                    z = typ+v
                    if z == c:
                        assert count==1 and v==j
                        continue
                    a0 = rk(z)
                    assert z in F and a0<d
                    w = count*comb(j,v)
                    mu -= mob[z]*w
                    row = grouped[a0]
                    for u,val in enumerate(F[z]):
                        row[u] += w*val
            f = [0]*(d+1)
            for q,row in enumerate(grouped):
                gap = d-q
                sign = (-1)**(gap+1)
                for u,val in enumerate(row):
                    a0 = sign*val
                    for y in range(u,u+gap+1):
                        f[y] += a0
            F[c],mob[c] = f,mu
            if d==r:
                total = f.copy()
                for q,row in enumerate(grouped):
                    gap = r-q
                    for u,val in enumerate(row):
                        total[u+gap] += (-1)**gap*val
                assert total.pop()==0 and total==total[::-1] and total[0]==(-1)**r*mu
        rem = total.copy()
        gamma = []
        for j in range((r-1)//2+1):
            gamma.append(rem[j])
            for i in range(r-2*j):
                rem[j+i] -= gamma[-1]*comb(r-1-2*j,i)
        assert not any(rem)
        G = sp.Poly.from_list(gamma[::-1],t,domain=sp.QQ)
        sq = G.sqf_part()
        st = sq.sturm()
        def var(vals):
            signs = [sp.sign(v) for v in vals if v]
            return sum(x!=y for x,y in zip(signs,signs[1:]))
        print("H",total,"\ngamma",gamma,"sqdeg",sq.degree(),
              "V",(var([f.LC()*(-1)**f.degree() for f in st]),
                   var([f.eval(0) for f in st])),flush=True)
        if r==11:
            ds = [1,2,7,9,10,35,48,59]
            print("scaled signs",ds,
                  [int(sp.sign(sum(a*(-1)**i*d**(5-i) for i,a in enumerate(gamma))))
                   for d in ds],flush=True)

    evaluate(pop+h[::-1]-h[E],True)
    if missing:
        evaluate(h,False)

for p in (2,3,4):
    for star in (False,True):
        solve(p,star)
solve(2,missing=True)
```
