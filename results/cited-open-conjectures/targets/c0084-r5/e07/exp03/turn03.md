```python
from collections import Counter, defaultdict
from itertools import combinations
import numpy as np

def e8():
    n = 8
    adj = [set() for _ in range(n)]
    A = 2*np.eye(n, dtype=np.int32)
    for a,b in [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]:
        a -= 1; b -= 1
        adj[a].add(b); adj[b].add(a); A[a,b] = A[b,a] = -1
    def simple(v,k):
        d = v[k]
        z = list(v); z[k] = -d
        for a in adj[k]: z[a] += d
        return tuple(z)
    def unit(k): return tuple(int(k==a) for a in range(n))
    roots = [unit(k) for k in range(n)]
    seen = set(roots)
    rp = [(-1,k) for k in range(n)]
    for h,r in enumerate(roots):
        for k in range(n):
            d = 2*r[k]-sum(r[a] for a in adj[k])
            if d >= 0: continue
            z = list(r); z[k] -= d; z = tuple(z)
            if z not in seen:
                seen.add(z); roots.append(z); rp.append((h,k))
    flags = [(1,0,0,0,0,0,0,1)]
    idx = {flags[0]:0}; parent = [(-1,-1)]; S = []
    F = [unit(0)]; G = [unit(7)]; P = [(1,)*n]
    for h,v in enumerate(flags):
        row = []
        for k in range(n):
            y = simple(v,k)
            if y not in idx:
                idx[y] = len(flags); flags.append(y); parent.append((h,k))
                for arr in (F,G,P): arr.append(simple(arr[h],k))
            row.append(idx[y])
        S.append(row)
    N = len(flags)
    S = np.array(S,np.int32).T
    P = np.array(P,np.int32)
    R = np.empty((len(roots),N),np.int32)
    for a,(h,k) in enumerate(rp):
        R[a] = S[k] if h<0 else S[k,R[h,S[k]]]
    def escape(arr):
        m = {}
        for a,b in enumerate(R[:,0]):
            if arr[b] == arr[0]: continue
            assert arr[b] not in m
            m[arr[b]] = a
        return np.array([m.get(v,-1) for v in arr],np.int32)
    ef,eg = escape(F),escape(G)
    inside = np.array([f!=F[0] and g!=G[0] for f,g in zip(F,G)])
    q = np.sum(inside[R],axis=0)-118
    cat = np.zeros(N,np.uint8)
    cat[inside & (ef>=0) & (ef==eg)] = 1
    cat[inside & (ef>=0) & (eg<0)] = 2
    cat[inside & (ef<0) & (eg>=0)] = 4
    cat[inside & (ef<0) & (eg<0)] = 8
    assert np.array_equal(cat!=0,inside & (q>0))
    def word(h):
        ks = []
        while h:
            h,k = parent[h]; ks.append(k)
        return ks
    # Independent reachability check: take all subwords of a reduced lift,
    # tracking their weight images, without using a quotient cover graph.
    zero = np.flatnonzero(inside & (q==0))
    beta = (1,0,1,1,1,1,1,1)
    seed = R[roots.index(beta),0]
    masks,neighbor_masks,survivor_counts = Counter(),Counter(),Counter()
    seed_hits = 0
    for h in zero:
        down = np.array([0],np.int32)
        for k in reversed(word(h)):
            down = np.union1d(down,S[k,down])
        seed_hits += int(np.any(down==seed))
        mask = int(np.bitwise_or.reduce(cat[down]))
        masks[mask] += 1
        if not mask: continue
        survivors = []
        for a,r in enumerate(roots):
            b = R[a,h]
            if not cat[b]: continue
            rr = np.array(r,np.int32); c = int(P[h]@rr)
            if c<0 and np.array_equal(P[h]-c*(A@rr),P[b]):
                survivors.append(int(cat[b]))
        survivor_counts[len(survivors)] += 1
        neighbor_masks[(mask,tuple(sorted(survivors)))] += 1
    print("E8 category bits: 1=shared escape, 2=only node 1 escapes,"
          " 4=only node 8 escapes, 8=no escapes")
    print("positive maxima by category",dict(Counter(map(int,cat[cat!=0]))))
    print("above-zero witness masks",dict(masks),"seed hits",seed_hits)
    print("witness mask and eligible positive categories",dict(neighbor_masks))
    print("survivor counts",dict(survivor_counts),flush=True)

def d8_certificate():
    n = 8
    T = [(a,b,s) for a,b in combinations(range(n),2) for s in (1,-1)]
    def refl(v,t):
        a,b,s = t; z = list(v); z[a],z[b] = s*v[b],s*v[a]
        return tuple(z)
    def make(k):
        dom = (1,)*k+(0,)*(n-k)
        return dom,{refl(dom,t):t for t in T if refl(dom,t)!=dom}
    f0,F = make(2); g0,G = make(4)
    def q(v):
        f = tuple(x//2 if abs(x)==2 else 0 for x in v)
        g = tuple((x>0)-(x<0) for x in v)
        if f==f0 or g==g0: return -1
        return 2-len({e for e in [F.get(f),G.get(g)] if e is not None})
    def sig(v):
        return (tuple(sorted(v[:2])),tuple(sorted(v[2:4])),
                tuple(sorted(abs(x) for x in v[4:] if x)))
    count = Counter(); outgoing = defaultdict(set); pos = set()
    for f,tf in F.items():
        for g,tg in G.items():
            if tf==tg or any(x and x!=y for x,y in zip(f,g)): continue
            v = tuple(x+y for x,y in zip(f,g))
            h = sig(v); count[h] += 1
            for t in T:
                a,b,s = t
                if v[a]-s*v[b]>=0: continue
                z = refl(v,t); d = q(z)
                if d==0: outgoing[h].add(sig(z))
                if d>0: pos.add(h)
    ids = {h:i for i,h in enumerate(sorted(count),1)}
    for h,i in ids.items():
        print("D8 signature",i,h,"size",count[h],"zero targets",
              sorted(ids[k] for k in outgoing[h]),"positive exit",h in pos)
e8()
d8_certificate()
```
