```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import defaultdict
from time import monotonic
import numpy as np
from pysat.solvers import Glucose4

# Extend the single-anchor search without a cubic table of mask triples.
# Store the eight possible edge flags in one byte. For the first two
# masks store only a representative under permutations of the anchor.
start = monotonic()
deadline = start + 255

def edgecode(E):
    return sum(1 << (j*(j-1)//2+i) for i,j in E)

bad = [defaultdict(set) for _ in range(3)]
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    E = {tuple(sorted(t)) for t in zip(p,p[1:])}
    for na in range(3):
        q = 6-na
        if na == 2 and (4,5) not in E:
            continue
        h = edgecode((i,j) for i,j in E if j<q)
        bad[na][h].add(tuple(sorted(sum(1<<i for i in range(q) if (i,j) in E)
                                    for j in range(q,6))))

def run(n, ceiling):
    full = (1<<n)-1
    # Optionally restrict the maximum NUMBER OF NEIGHBORS in A. The
    # unrestricted ceiling n-3 uses the proved three-nonneighbor bound.
    masks = [u for u in range(full+1) if u.bit_count()<=ceiling]
    m = np.array(masks,dtype=np.int32)
    K = len(m)
    ix = {s:i for i,s in enumerate(masks)}
    bits = range(n)
    pairs = list(combinations(bits,2))
    E3 = list(combinations(range(3),2))
    reps = {}
    permcache = {}
    @lru_cache(None)
    def canon(x,y):
        order = tuple(sorted(bits,key=lambda i:(-((x>>i)&1),-((y>>i)&1),i)))
        if order not in permcache:
            image = sum(((m>>a)&1)<<i for i,a in enumerate(order))
            permcache[order] = np.array([ix[int(s)] for s in image],dtype=np.int32)
        pm = permcache[order]
        return int(pm[ix[x]]),int(pm[ix[y]]),pm
    for i in range(ceiling+1):
        x = (1<<i)-1
        for y in masks:
            a,b,_ = canon(x,y)
            reps.setdefault((a,b),len(reps))
    reps = list(reps)
    rk = {key:i for i,key in enumerate(reps)}
    orbits = []
    sym = []
    for i,j in reps:
        x,y = masks[i],masks[j]
        cells = [sum(1<<a for a in bits if ((x>>a)&1)+2*((y>>a)&1)==b)
                 for b in range(4)]
        oi = {}
        root = []
        for k,z in enumerate(masks):
            key = tuple((z&s).bit_count() for s in cells)
            oi.setdefault(key,k)
            root.append(oi[key])
        orbits.append(np.array(root))
        items = []
        for k in oi.values():
            vs = (x,y,masks[k])
            dests = []
            for p in permutations(range(3)):
                a,b,pm = canon(vs[p[0]],vs[p[1]])
                dest = rk[a,b],int(pm[ix[vs[p[2]]]])
                mapping = [sum(((f>>E3.index(tuple(sorted((p[u],p[v])))))&1)<<j
                               for j,(u,v) in enumerate(E3)) for f in range(8)]
                dests.append((dest,mapping))
            items.append((k,dests))
        sym.append(items)
    def close(L):
        old = L.copy()
        for h,items in enumerate(sym):
            for k,ds in items:
                b = int(old[h,k])
                if b:
                    for (g,j),mp in ds:
                        mask = int(old[g,j])
                        if mask!=255:
                            b &= sum(((mask>>mp[f])&1)<<f for f in range(8))
                            if not b:
                                break
                L[h,k] = b
            L[h] = L[h,orbits[h]]

    @lru_cache(maxsize=256)
    def four(h,e,r):
        i,j = reps[h]
        E = {(2,3)}
        if e: E.add((0,1))
        if r&1: E.add((0,2))
        if r&2: E.add((1,2))
        tab = np.zeros((16,16),bool)
        for t,u in bad[2].get(edgecode(E),()):
            tab[t,u] = tab[u,t] = True
        ok = np.ones((K,K),bool)
        if tab.any():
            sig = [np.asarray(((masks[i]>>a)&1) + 2*((masks[j]>>a)&1) +
                              4*((m[:,None]>>a)&1) + 8*((m[None,:]>>a)&1),
                              dtype=np.uint8) for a in bits]
            for a,b in pairs:
                ok &= ~tab[sig[a],sig[b]]
        return ok

    def outside(L):
        out = L.copy()
        for h,(i,j) in enumerate(reps):
            if monotonic()>deadline:
                raise TimeoutError
            avail = full ^ (masks[i]|masks[j])
            inc = (m[:,None] & ~m[None,:] & avail)!=0
            inc &= inc.T.copy()
            for e in range(2):
                at = ((L[h]>>e)&1).astype(bool)
                W = inc & four(h,e,0) & at[:,None] & at[None,:]
                # W is symmetric: a witness is an unordered pair of D
                # masks with opposite private neighbors in the safe A set.
                for r in range(4):
                    f = e+2*r
                    R = four(h,e,r)
                    for k,_ in sym[h]:
                        if int(L[h,k])&(1<<f):
                            if not W[np.ix_(R[k],R[k])].any():
                                out[h,k] &= np.uint8(255^(1<<f))
            out[h] = out[h,orbits[h]]
        close(out)
        return out

    @lru_cache(None)
    def base(e,r):
        # x,z,c0,c1,d0,d1.  z,c0,c1 lie in C; c0,c1,d0,d1
        # form the required rectangle missed by x and anchor guard a.
        E = {(1,2),(1,3),(2,3),(4,5),(2,4),(3,5)}
        if e: E.add((0,1))
        if r&1: E.add((1,4))
        if r&2: E.add((1,5))
        cnf = []
        for v in range(6):
            cnf.append([1+6*n+K*v+i for i in range(K)])
            for i,s in enumerate(masks):
                t = 1+6*n+K*v+i
                for a in bits:
                    b = 1+n*v+a
                    cnf.append([-t,b if s>>a&1 else -b])
        for na in range(3):
            for I in combinations(range(6),6-na):
                h = edgecode((a,b) for a,b in combinations(range(len(I)),2)
                             if (I[a],I[b]) in E)
                for pr in bad[na].get(h,()):
                    for aa in permutations(bits,na):
                        cnf.append([(-1-n*v-a if s>>u&1 else 1+n*v+a)
                                    for a,s in zip(aa,pr) for u,v in enumerate(I)])
        return cnf,[(c,d,int((0,c) in E)+4*int((c,d) in E))
                    for c in (1,2,3) for d in (4,5)]

    def anchor(L):
        P = np.zeros((len(reps),2),bool)
        for i in sorted({i for i,j in reps}):
            if monotonic()>deadline:
                raise TimeoutError
            x = masks[i]
            rows = []
            for y in masks:
                a,b,pm = canon(x,y)
                rows.append(L[rk[a,b],pm])
            T = np.array(rows)
            for e in (0,1):
                need = {}
                for h,(ii,j) in enumerate(reps):
                    if ii!=i or not (L[h] & (85<<e)).any():
                        continue
                    cells = {}
                    for a in bits:
                        cells[(x>>a)&1,(masks[j]>>a)&1] = a
                    need[h] = set(cells.values())
                for r in (0,1,3):
                    if not any(need.values()):
                        break
                    cnf,flags = base(e,r)
                    with Glucose4(bootstrap_with=cnf) as sol:
                        sol.add_clause([1+6*n+i])
                        # For each source mask, encode its allowed or its
                        # forbidden targets, whichever takes fewer literals.
                        for c,d,f in flags:
                            good = ((T>>f)&1).astype(bool)
                            for u in range(K):
                                v0 = -1-6*n-K*c-u
                                no = np.flatnonzero(~good[u])
                                if not len(no):
                                    continue
                                if 2*len(no)>1+int(good[u].sum()):
                                    sol.add_clause([v0]+(1+6*n+K*d+
                                                   np.flatnonzero(good[u])).tolist())
                                else:
                                    for v in no:
                                        sol.add_clause([v0,-1-6*n-K*d-int(v)])
                        for h,rem in need.items():
                            j = reps[h][1]
                            for a in sorted(rem):
                                ass = [1+6*n+K+j]+[-1-v*n-a for v in (2,3,4,5)]
                                if sol.solve(assumptions=ass):
                                    rem.remove(a)
                for h,rem in need.items():
                    P[h,e] = not rem
        out = L.copy()
        for h in range(len(reps)):
            for e in (0,1):
                if not P[h,e]:
                    out[h] &= np.uint8(255^(85<<e))
        close(out)
        return out,P

    pop = np.array([v.bit_count() for v in range(256)])
    print("anchor / degree ceiling / masks / ordered pair orbits:",
          n,ceiling,K,len(reps),flush=True)
    L = np.full((len(reps),K),255,np.uint8)
    for step in range(1,21):
        mid = outside(L)
        nxt,P = anchor(mid)
        print("round",step,"outside, joint flag counts (canonical first pair):",
              int(pop[mid].sum()),int(pop[nxt].sum()),
              "supported nonedge/edge pair orbits",P.sum(axis=0).tolist(),
              "elapsed",round(monotonic()-start,1),flush=True)
        if not nxt.any() or np.array_equal(nxt,L):
            print("result",n,ceiling,"empty" if not nxt.any() else "nonempty fixed point",
                  flush=True)
            return
        L = nxt

try:
    for n in (6,7,8,9):
        run(n,n-3)
except TimeoutError:
    print("time limit; no conclusion for unfinished anchor size")
```
