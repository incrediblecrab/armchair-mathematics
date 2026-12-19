```python
from itertools import permutations, combinations
from functools import reduce
from operator import or_, and_
from math import gcd
from time import monotonic
import numpy as np

L = [tuple((j-a) % 7 for a in (0,1,3)) for j in range(7)]
def rot(x,s,n):
    return ((x << s) | (x >> (n-s))) & ((1 << n)-1)

# Allow coincident shifts. A projected line is redundant if another
# projected line is a subset of it (the corresponding hole set is larger).
def partitions(prefix, r):
    k = max(prefix)+1
    if len(prefix) == 7:
        if k == r:
            yield prefix
        return
    for i in range(min(k+1,r)):
        if max(k,i+1) + 6-len(prefix) >= r:
            yield from partitions(prefix+(i,),r)

def templates(r):
    seen = {}
    for p in partitions((0,),r):
        for perm in permutations(range(r)):
            t = tuple(perm[i] for i in p)
            A = {reduce(or_, (1 << t[i] for i in line)) for line in L}
            key = tuple(sorted(x for x in A if not any(y != x and y & x == y for y in A)))
            seen.setdefault(key,t)
    active = {}
    for key,t in seen.items():
        # A common label puts every omission in one d-cube.
        # For <=3 generators: if max size <=d-2, use the union bound;
        # if max size is d-1, at most half of each other cube is new,
        # since each generator's union with the largest has size <=d.
        # A size-d generator contains every other generator.
        if reduce(and_,key) or len(key) <= 3:
            continue
        coeff = {}
        for j in range(1,len(key)+1):
            for part in combinations(key,j):
                a = reduce(or_,part)
                coeff[a] = coeff.get(a,0) + (1 if j%2 else -1)
        active[key] = (t,{a:c for a,c in coeff.items() if c})
    masks = sorted({a for _,coeff in active.values() for a in coeff})
    mat = np.array([[coeff.get(a,0) for _,coeff in active.values()] for a in masks],
                   dtype=np.int32)
    gen = sorted({a for key in active for a in key})
    print("r",r,"distinct_clutters",len(seen),"needing_search",len(active),flush=True)
    return masks,mat,list(active.values()),gen

templates_by_r = {r:templates(r) for r in range(1,8)}

def certificate(n,D,t):
    X = [rot(D,s,n) for s in t]
    H = [reduce(and_, (X[i] for i in line)) for line in L]
    full = (1 << n)-1
    B = full ^ D
    assert all(any(rot(B,s,n) & (h|k) == 0 for s in t) for h in H for k in H)
    N = sum(any(z & h == z for h in H) for z in range(1 << n))
    pts = lambda z: tuple(i for i in range(n) if (z >> i) & 1)
    return dict(n=n,D=pts(D),t=t,H=list(map(pts,H)),N=N,cap=1 << D.bit_count())

def search(n):
    full = (1 << n)-1
    seen = bytearray(full+1)
    units = [u for u in range(1,n+1) if gcd(u,n)==1]
    Ds = []
    for D in range(full+1):
        if seen[D]:
            continue
        Ds.append(D)
        pts = [s for s in range(n) if D >> s & 1]
        for u in units:
            v = sum(1 << ((u*s)%n) for s in pts)
            for s in range(n):
                seen[rot(v,s,n)] = 1
    wp = np.array([1 << x.bit_count() for x in range(full+1)],dtype=np.int32)
    total = [0,0]
    evaluated = [0,0]
    ties = [0,0]
    best = [None,None]
    for r in range(1,min(7,n)+1):
        masks,mat,layouts,gen = templates_by_r[r]
        if not layouts:
            continue
        typ = int(r == 7)
        seen = set()
        T = []
        for tail in combinations(range(1,n),r-1):
            t = (0,)+tail
            code = sum(1 << s for s in t)
            if code not in seen:
                T.append(t)
                seen.update(rot(code,s,n) for s in range(n))
        T = np.array(T,dtype=np.intp)
        total[typ] += len(Ds)*len(T)*len(layouts)
        # Each column stores W(A) for one mask A of used shift labels.
        # Identify all shift subsets equivalent by a common cyclic translation.
        idx = {}
        reps = []
        gather = []
        for a in masks:
            ix = [i for i in range(r) if a >> i & 1]
            codes = (1 << T[:,ix]).sum(axis=1)
            col = []
            for code in codes.tolist():
                if code not in idx:
                    j = len(reps)
                    reps.append(tuple(i for i in range(n) if code >> i & 1))
                    idx.update((rot(code,s,n),j) for s in range(n))
                col.append(idx[code])
            gather.append(col)
        gather = np.array(gather,dtype=np.intp).T.copy()
        gen_cols = [masks.index(a) for a in gen]
        groups = []
        for k in range(1,r+1):
            js = [i for i,rep in enumerate(reps) if len(rep)==k]
            if js:
                groups.append((js,np.array([reps[i] for i in js],dtype=np.intp)))
        for start in range(0,len(Ds),16):
            batch = Ds[start:start+16]
            X = np.array([[rot(D,s,n) for s in range(n)] for D in batch],dtype=np.int32)
            weights = np.empty((len(batch),len(reps)),dtype=np.int32)
            for js,ss in groups:
                weights[:,js] = wp[np.bitwise_and.reduce(X[:,ss],axis=2)]
            cap = wp[batch]
            maxw = weights[:,gather[:,gen_cols]].max(axis=2)
            b,q = np.nonzero(8*maxw > cap[:,None])
            if not len(b):
                continue
            W = weights[b[:,None],gather[q]]
            N = W @ mat
            evaluated[typ] += N.size
            if np.any(N > cap[b,None]):
                row,c = map(int,np.argwhere(N > cap[b,None])[0])
                t = tuple(int(T[q[row],i]) for i in layouts[c][0])
                obj = certificate(n,batch[b[row]],t)
                assert obj["N"] == N[row,c] > obj["cap"]
                print("COUNTEREXAMPLE",obj,flush=True)
                return True
            ties[typ] += int(np.count_nonzero(N == cap[b,None]))
            below = np.where(N < cap[b,None],N,-1).max(axis=1)
            scaled = below.astype(np.int64) * ((1 << n)//cap[b])
            row = int(scaled.argmax())
            if below[row] >= 0 and (best[typ] is None or scaled[row] > best[typ][0]):
                c = int(np.flatnonzero(N[row] == below[row])[0])
                t = tuple(int(T[q[row],i]) for i in layouts[c][0])
                best[typ] = (int(scaled[row]),int(below[row]),int(cap[b[row]]),batch[b[row]],t)
    print("n",n,"all_D_affine_reps",len(Ds),"repeated_then_distinct",
          "pre_screen",total,"evaluated",evaluated,"ties",ties,
          "best_screened_strict",[z[1:3] if z else None for z in best],flush=True)
    if n in (12,17) and best[0]:
        _,z,cap,D,t = best[0]
        obj = certificate(n,D,t)
        assert (obj["N"],obj["cap"]) == (z,cap)
        print("repeated_strict_witness",obj,flush=True)
    return False

start = monotonic()
for n in range(1,21):
    if search(n) or monotonic()-start > 140 or (n >= 18 and monotonic()-start > 65):
        break
```
