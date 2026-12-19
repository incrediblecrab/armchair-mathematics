```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

def experiment(n):
    full = (1 << n) - 1
    def rot(x, j):
        return ((x << j) | (x >> (n-j))) & full
    def verts(x):
        return tuple(i for i in range(n) if x >> i & 1)
    def mask(vs):
        return sum(1 << i for i in vs)
    def show(cap):
        return tuple(verts(x) for x in cap)

    # A short odd cycle uses either one hub and 1 or 3 rim edges,
    # or two hubs, one common neighbor, and one rim edge.
    H = [mask(T) for d in (3,4) for T in combinations(range(n),d)]
    H = [x for x in H if not x & (rot(x,1) | rot(x,3))]
    adj = {x:rot(x,1) | rot(x,n-1) for x in H}
    idx = {x:i for i,x in enumerate(H)}
    ban = {x:sum(1 << idx[y] for y in H if x & y and adj[x] & y) for x in H}

    caps = {(x,) for x in H}
    for x in H:
        V = verts(x)
        faces = []
        for a,b in zip(V,V[1:]+V[:1]):
            faces.append(mask((a+j)%n for j in range((b-a)%n+1)))
        for y in H:
            if not ((ban[x] >> idx[y]) & 1) and any((y & f)==y for f in faces):
                caps.add(tuple(sorted((x,y))))
    caps = sorted(caps, key=lambda a:(len(a),a))
    transforms = []
    for sign in (1,-1):
        for j in range(n):
            transforms.append({x:mask((sign*i+j)%n for i in verts(x)) for x in H})
    seen = set()
    reps = []
    for cap in caps:
        if cap not in seen:
            orbit = {tuple(sorted(t[x] for x in cap)) for t in transforms}
            reps.append((cap,len(orbit)))
            seen.update(orbit)
    assert len(seen)==len(caps)

    # Exhaust all homomorphisms of the rim into C_q, modulo target
    # rotations and reflection: the first directed edge can be fixed to 0,1.
    def walk_bits(q):
        walks = []
        for tail in product((-1,1), repeat=n-1):
            if (1+sum(tail))%q:
                continue
            row = [0,1]
            for s in tail[:-1]:
                row.append((row[-1]+s)%q)
            walks.append(row)
        W = np.array(walks,dtype=int)
        common = (1 << ((W+1)%q)) | (1 << ((W-1)%q))
        result = {}
        for x in H:
            ok = np.bitwise_and.reduce(common[:,verts(x)],axis=1)!=0
            result[x] = int.from_bytes(np.packbits(ok,bitorder="little").tobytes(),"little")
        return result

    c7,c5 = walk_bits(7),walk_bits(5)
    parity = mask(range(0,n,2))
    def info(c):
        x,y = c[0],c[-1]
        bip = all(not (z & parity and z & (full ^ parity)) for z in c)
        return ((1<<idx[x]) | (1<<idx[y]), bip, c7[x]&c7[y], c5[x]&c5[y])
    infos = [(*info(c),sum(x.bit_count() for x in c),c) for c in caps]
    counts = Counter()
    examples = {}
    for a,mult in reps:
        _,bi,u,v = info(a)
        forbidden = ban[a[0]] | ban[a[-1]]
        dega = sum(x.bit_count() for x in a)
        for key,bj,s,t,degb,b in infos:
            if forbidden & key:
                tag = "short odd cycle"
            elif bi and bj:
                tag = "bipartite"
            elif u & s:
                tag = "C7, nonbipartite"
            elif v & t:
                tag = "C5 but not C7"
            else:
                tag = "not C5"
            counts[tag] += mult
            if tag in ("C5 but not C7","not C5") and dega+degb > examples.get(tag,(-1,))[0]:
                examples[tag] = (dega+degb,a,b)
    assert sum(counts.values())==len(caps)**2
    print("C",n,"single neighborhoods",len(H),"positioned caps",len(caps),
          "cap orbits",len(reps),"ordered, labeled-rim gluing counts",dict(counts),flush=True)

    # Solve the rim LP and accept an optimum only after exact primal and
    # dual checks over every rim state (including nonmaximal states).
    states = np.array([s for s in range(full+1) if not s & rot(s,1)],dtype=int)
    def exact(a,b):
        hubs = a+b
        A = np.array([((states>>i)&1) for i in range(n)]+
                     [(states & h)==0 for h in hubs],dtype=int)
        res = linprog(np.ones(len(states)), A_ub=-A, b_ub=-np.ones(len(A)),
                      bounds=(0,None),method="highs")
        assert res.success
        def frac(x):
            return Fraction(float(x)).limit_denominator(1000000)
        cols = [(int(j),frac(res.x[j])) for j in np.flatnonzero(res.x)]
        dual = [frac(x) for x in -res.ineqlin.marginals]
        assert all(w>=0 for w in dual) and all(w>=0 for _,w in cols)
        assert all(sum(w for j,w in cols if row[j])>=1 for row in A)
        alpha = max(sum(w for w,k in zip(dual,col) if k) for col in A.T)
        val = sum(w for _,w in cols)
        assert alpha==1 and sum(dual)==val
        print("caps",show(a),show(b),"states",len(states),"exact chi_f",str(val),
              "dual",",".join(map(str,dual)),"primal(mask,mass)",
              [(int(states[j]),str(w)) for j,w in cols],flush=True)

    if n==12:
        exact((mask((0,2,7)),),())
    for tag,(_,a,b) in examples.items():
        print("example category:",tag)
        exact(a,b)

for n in (12,14):
    experiment(n)
```
