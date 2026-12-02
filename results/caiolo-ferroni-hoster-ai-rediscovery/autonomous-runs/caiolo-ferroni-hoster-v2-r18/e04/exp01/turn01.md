```python
from itertools import combinations, product
from collections import Counter
from math import prod
import sympy as sp

z = sp.symbols("z")

def experiment(q):
    n = 5
    pw = [q**i for i in range(n)]
    vectors = list(product(range(q), repeat=n))
    def enc(v):
        return sum(a*p for a,p in zip(v,pw))
    if q == 4:
        mul = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
    else:
        mul = [[a*b % q for b in range(q)] for a in range(q)]
    scale = [[0]*q**n for _ in range(q)]
    for v in vectors:
        for a in range(q):
            scale[a][enc(v)] = enc([mul[a][b] for b in v])
    if q in (2,4):
        def add(a,b): return a ^ b
    else:
        sums = [[0]*q**n for _ in range(q**n)]
        for a in vectors:
            row = sums[enc(a)]
            for b in vectors:
                row[enc(b)] = enc([(x+y)%q for x,y in zip(a,b)])
        def add(a,b): return sums[a][b]

    points = [v for v in vectors if next((a for a in v if a),0)==1]
    pointid = {}
    for j,v in enumerate(points):
        for a in range(1,q):
            pointid[scale[a][enc(v)]] = j
    masks, ranks = [], []
    for r in range(n+1):
        for piv in combinations(range(n),r):
            free = [(i,j) for i in range(r) for j in range(piv[i]+1,n) if j not in piv]
            for vals in product(range(q),repeat=len(free)):
                rows = [pw[j] for j in piv]
                for (i,j),v in zip(free,vals):
                    rows[i] += v*pw[j]
                space = [0]
                mask = 0
                for b in rows:
                    mask |= sum(1 << pointid[add(b,w)] for w in space)
                    space = [add(w,scale[a][b]) for a in range(q) for w in space]
                masks.append(mask)
                ranks.append(r)
    mid = {m:i for i,m in enumerate(masks)}
    N = len(masks)
    assert len(mid)==N
    rank_by_size = {(q**i-1)//(q-1):i for i in range(6)}

    # Two permutations of the six vectors e1,...,e5,-sum(ei).
    last = scale[1 if q in (2,4) else q-1][sum(pw)]
    acts = []
    for columns in ([pw[1],pw[0],*pw[2:]], [*pw[1:],last]):
        pm = []
        for v in points:
            a = 0
            for b,c in zip(v,columns):
                a = add(a,scale[b][c])
            pm.append(1 << pointid[a])
        act = []
        for m in masks:
            image = 0
            while m:
                b = m & -m
                image |= pm[b.bit_length()-1]
                m -= b
            act.append(mid[image])
        acts.append(act)
    def orbit(seed, lookup, paired):
        lookup[seed] = seed
        todo = [seed]
        while todo:
            a = todo.pop()
            for g in acts:
                b = (g[a[0]],g[a[1]]) if paired else g[a]
                if b not in lookup:
                    lookup[b] = seed
                    todo.append(b)

    uc, ureps = {}, []
    for u in range(N):
        if u not in uc:
            orbit(u,uc,False)
            ureps.append(u)
    subs = {u:[i for i,m in enumerate(masks) if not m & ~masks[u]] for u in ureps}
    Dmask = sum(1 << pointid[a] for a in [*pw,last])
    dspan = {}
    gc, profile = {}, {}
    for u in ureps:
        ds = masks[u] & Dmask
        if ds not in dspan:
            dspan[ds] = next(m for m in masks if m & ds == ds)
        s = dspan[ds]
        rs = rank_by_size[s.bit_count()]
        h = Counter()
        for w in subs[u]:
            if ranks[w]+rs-rank_by_size[(masks[w]&s).bit_count()] != ranks[u]:
                continue
            if (u,w) not in gc:
                orbit((u,w),gc,True)
            h[gc[u,w]] += 1
        profile[u] = h

    # An edge weight (multiplicity,c) means multiplicity*prod_{i<c}(z-q^i).
    gr = list(dict.fromkeys(gc.values()))
    types = sorted(gr+ureps,key=lambda a:ranks[a[0]] if isinstance(a,tuple) else ranks[a]+1)
    rank = [ranks[a[0]] if isinstance(a,tuple) else ranks[a]+1 for a in types]
    idx = {a:i for i,a in enumerate(types)}
    edges = []
    for a in types:
        h = Counter()
        if isinstance(a,tuple):
            u,w = a
            for v in subs[u]:
                if v==u: continue
                b = gc.get((v,mid[masks[w]&masks[v]]))
                if b is not None: h[idx[b],0] += 1
        else:
            for v,L in Counter(uc[v] for v in subs[a]).items():
                if v != a: h[idx[v],0] += L
                for b,m in profile[v].items():
                    c = ranks[v]-ranks[b[1]]
                    h[idx[b],c] += L*m*q**ranks[v]
        edges.append([(j,c,m) for (j,c),m in h.items()])
    assert types[0]==(0,0) and rank[-1]==6
    def evaluate(Z):
        fall = [prod(Z-q**j for j in range(i)) for i in range(6)]
        F, flags = [[1]], [{0:1}]
        for i in range(1,len(types)):
            r = rank[i]
            p = [0]*(r+1)
            f = Counter()
            H = [0]*(r+1)
            for j,c,m in edges[i]:
                w = m*fall[c]
                if not w: continue
                d = r-rank[j]
                a = -(-1)**d*w
                for l,t in enumerate(F[j]):
                    for b in range(d+1): p[l+b] += a*t
                    H[l+d] -= a*t
                bit = 1 << (rank[j]-1) if rank[j] else 0
                for mask,t in flags[j].items(): f[mask|bit] += w*t
            F.append(p)
            flags.append(f)
        H = [a+b for a,b in zip(H,p)]
        assert H[-1]==0 and H[:-1]==H[:-1][::-1]
        A = H[0]
        B = H[1]-5*A
        C = H[2]-10*A-3*B
        assert f[1]==(q**6-1)//(q-1)+6*q*(Z-1)
        beta = [f[m] for m in range(32)]
        for l in range(5):
            for m in range(32):
                if m & (1<<l): beta[m] -= beta[m^(1<<l)]
        gamma = [sum(beta[31^m] for m in range(16)
                     if m.bit_count()==k and not m & (m<<1)) for k in range(3)]
        assert gamma==[A,B,C]
        return A,B,C
    data = [evaluate(Z) for Z in range(1,8)]
    assert data[0][0]==q**15
    polys = [sp.Poly(sp.interpolate([(i+1,data[i][j]) for i in range(6)],z),z)
             for j in range(3)]
    assert tuple(p.eval(7) for p in polys)==data[6]
    A,B,C = polys
    disc = B*B-4*A*C
    intervals = disc.intervals(eps=sp.Rational(1,10**6))
    print("q =",q,"subspaces/subspace types/graph types =",N,len(ureps),len(gr))
    for name,p in zip("ABC",polys):
        print(name,"coefficients in ascending powers of z:",p.all_coeffs()[::-1])
    print("D real root isolators with multiplicities:",intervals)
    print("D(1), D(q), shifted D coefficient signs:",
          disc.eval(1),disc.eval(q),
          [sp.sign(a) for a in disc.shift(1).all_coeffs()[::-1]])
    E = max([1]+[b for (a,b),m in intervals])
    power,k,hits = 1,1,[]
    while power<=E or power//q<=E:
        if disc.eval(power)<0: hits.append((k,power,[p.eval(power) for p in polys]))
        power *= q
        k += 1
    print("negative powers through all roots:",hits,
          "eventual sign:",sp.sign(disc.LC()),flush=True)

for q in (2,3,4):
    experiment(q)
```
