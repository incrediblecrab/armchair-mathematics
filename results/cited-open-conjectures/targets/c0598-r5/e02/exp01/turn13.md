```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from pysat.solvers import Glucose4

# Finish the interrupted 9-vertex anchor test. Cache the static P6
# exclusions as bitsets, independently of the current witness obligations.
start = monotonic()
deadline = start + 255
def clock():
    if monotonic() > deadline:
        raise TimeoutError

def ec(E):
    return sum(1 << (j*(j-1)//2+i) for i,j in E)

bad = [defaultdict(set) for _ in range(3)]
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    E = {tuple(sorted(e)) for e in zip(p,p[1:])}
    for na in range(3):
        q = 6-na
        if na==2 and (4,5) not in E:
            continue
        bad[na][ec((i,j) for i,j in E if j<q)].add(tuple(sorted(
            sum(1<<i for i in range(q) if (i,j) in E) for j in range(q,6))))

E3 = list(combinations(range(3),2))
P3 = list(permutations(range(3)))
def moveflag(f,p):
    return sum(((f>>E3.index(tuple(sorted((p[i],p[j])))))&1)<<j0
               for j0,(i,j) in enumerate(E3))
remap = {p:np.array([sum(((u>>moveflag(f,p))&1)<<f for f in range(8))
                       for u in range(256)],dtype=np.uint8) for p in P3}

# For four outside vertices x,y,z,w, with z,w in one clique and
# w missed by both guards, admissibility depends only on the support
# of the 16 incidence patterns of A. A repeated row cannot help form
# an induced P6 since the two anchor vertices would be true twins.
tabs = []
ss = np.arange(65536,dtype=np.int32)
for f in range(8):
    E = {(2,3)} | {e for j,e in enumerate(E3) if f>>j&1}
    ok = np.ones(65536,bool)
    for t,u in bad[2].get(ec(E),()):
        assert t!=u
        ok &= (ss & ((1<<t)|(1<<u))) != ((1<<t)|(1<<u))
    tabs.append(ok)

def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def run(n):
    bits = range(n)
    masks = [v for v in range(1<<n) if v.bit_count()<=n-3]
    M = np.array(masks,dtype=np.int32)
    K = len(M)
    ix = {v:i for i,v in enumerate(masks)}
    full = (1<<n)-1
    @lru_cache(None)
    def image(p):
        dest = sum(((M>>a)&1)<<i for i,a in enumerate(p))
        return np.array([ix[int(s)] for s in dest],dtype=np.int32)
    @lru_cache(None)
    def canon(i,j):
        x,y = masks[i],masks[j]
        p = tuple(sorted(bits,key=lambda a:(-((x>>a)&1),-((y>>a)&1),a)))
        pm = image(p)
        return int(pm[i]),int(pm[j]),pm
    reps = sorted({canon(ix[(1<<d)-1],j)[:2] for d in range(n-2) for j in range(K)})
    rid = {ij:h for h,ij in enumerate(reps)}
    O,K0 = len(reps),K
    orb = np.zeros((O,K),dtype=np.int32)
    keys = []
    syms = {p:([],[]) for p in P3}
    for h,(i,j) in enumerate(reps):
        x,y = masks[i],masks[j]
        cells = [sum(1<<a for a in bits if ((x>>a)&1)+2*((y>>a)&1)==b)
                 for b in range(4)]
        seen = {}
        for k,z in enumerate(masks):
            key = tuple((z&s).bit_count() for s in cells)
            seen.setdefault(key,k)
            orb[h,k] = seen[key]
        keys.append(np.array(list(seen.values()),dtype=np.int32))
        for k in keys[-1]:
            V = i,j,int(k)
            for p in P3:
                ii,jj,pm = canon(V[p[0]],V[p[1]])
                src,dst = syms[p]
                src.append(h*K+int(k))
                dst.append(rid[ii,jj]*K+int(pm[V[p[2]]]))
    syms = {p:(np.array(a),np.array(b)) for p,(a,b) in syms.items()}
    row = np.arange(O)[:,None]

    def close(L):
        # First propagate pair-stabilizer orbits. Then intersect all
        # six permutations, using a frozen source to avoid order effects.
        L = L[row,orb]
        old = L.ravel().copy()
        out = L.ravel()
        for p,(src,dst) in syms.items():
            out[src] &= remap[p][old[dst]]
        return L[row,orb]

    A = np.array([((M>>a)&1).astype(np.uint16) for a in bits])
    def supports(h,Z):
        i,j = reps[h]
        support = np.zeros((len(Z),K),np.uint16)
        for a in bits:
            base = int(A[a,i])+2*int(A[a,j])
            sig = base + (A[a,Z,None]<<2) + (A[a,None,:]<<3)
            support |= np.left_shift(np.uint16(1),sig)
        return support

    @lru_cache(None)
    def data(h):
        clock()
        i,j = reps[h]
        safe = full ^ (masks[i]|masks[j])
        inc = (M[:,None] & ~M[None,:] & safe)!=0
        inc &= inc.T.copy()
        Z = keys[h]
        W = [[],[]]
        R = [[] for _ in range(8)]
        # Keep all rows only for a pair of prospective witnesses.
        # For a retained z, one row per stabilizer orbit suffices.
        pos = set(map(int,Z))
        for lo in range(0,K,64):
            block = np.arange(lo,min(K,lo+64))
            S = supports(h,block)
            for e in range(2):
                valid = inc[block] & tabs[e][S]
                W[e].extend(map(pack,valid))
            inds = [j for j,k in enumerate(block) if int(k) in pos]
            if inds:
                S = S[inds]
                for f in range(8):
                    R[f].extend(map(pack,tabs[f][S]))
        assert all(len(rr)==len(Z) for rr in R)
        assert np.all(Z[:-1]<Z[1:])
        return W,R

    def outside(L):
        out = L.copy()
        for h in range(O):
            if not L[h].any():
                continue
            W,R = data(h)
            Z = keys[h]
            for f in range(8):
                e = f&1
                selected = (L[h] & (1<<e))!=0
                live = pack(selected)
                for pos in np.flatnonzero(L[h,Z] & (1<<f)):
                    allowed = R[f][pos] & live
                    todo = allowed
                    while todo:
                        b = todo & -todo
                        if W[e][b.bit_length()-1] & allowed:
                            break
                        todo ^= b
                    else:
                        out[h,Z[pos]] &= np.uint8(255^(1<<f))
        return close(out)

    def tv(v,i):
        return 1+6*n+K*v+i

    @lru_cache(None)
    def base(e,r):
        E = {(1,2),(1,3),(2,3),(4,5),(2,4),(3,5)}
        if e: E.add((0,1))
        if r&1: E.add((1,4))
        if r&2: E.add((1,5))
        cnf = []
        for v in range(6):
            cnf.append([tv(v,i) for i in range(K)])
            for i,s in enumerate(masks):
                cnf.extend([[-tv(v,i),1+v*n+a if s>>a&1 else -1-v*n-a] for a in bits])
        for na in range(3):
            for I in combinations(range(6),6-na):
                g = ec((u,v) for u,v in combinations(range(len(I)),2) if (I[u],I[v]) in E)
                for pr in bad[na].get(g,()):
                    for aa in permutations(bits,na):
                        cnf.append([(-1-n*v-a if s>>k&1 else 1+n*v+a)
                                    for a,s in zip(aa,pr) for k,v in enumerate(I)])
        return cnf,[(c,d,int((0,c) in E)+4*int((c,d) in E))
                    for c in (1,2,3) for d in (4,5)]

    def anchor(L):
        out = L.copy()
        count = [0,0]
        for i in sorted({i for i,j in reps}):
            clock()
            hs = [h for h,(ii,j) in enumerate(reps) if ii==i and L[h].any()]
            if not hs:
                continue
            T = np.empty((K,K),np.uint8)
            for j in range(K):
                a,b,pm = canon(i,j)
                T[j] = L[rid[a,b],pm]
            @lru_cache(None)
            def constraints(c,d,f):
                # Share clauses across all r branches of this guard.
                G = (T & (1<<f))!=0
                cc = []
                for u,v0 in enumerate(range(tv(c,0),tv(c,K))):
                    g = G[u]
                    yes = int(g.sum())
                    if yes==K:
                        continue
                    if 1+yes < 2*(K-yes):
                        cc.append([-v0]+(tv(d,0)+np.flatnonzero(g)).tolist())
                    else:
                        cc.extend([[-v0,-tv(d,int(v))] for v in np.flatnonzero(~g)])
                return cc
            for e in (0,1):
                need = {}
                for h in hs:
                    if not (L[h] & (85<<e)).any():
                        continue
                    j = reps[h][1]
                    cells = {}
                    for a in bits:
                        cells[int(A[a,i]),int(A[a,j])] = a
                    need[h] = set(cells.values())
                for r in (0,1,3):
                    if not any(need.values()):
                        break
                    cnf,flags = base(e,r)
                    with Glucose4(bootstrap_with=cnf) as sol:
                        sol.add_clause([tv(0,i)])
                        for c,d,f in flags:
                            sol.append_formula(constraints(c,d,f))
                        for h,rem in need.items():
                            j = reps[h][1]
                            for a in sorted(rem):
                                ass = [tv(1,j)]+[-1-n*v-a for v in (2,3,4,5)]
                                if sol.solve(assumptions=ass):
                                    rem.remove(a)
                for h,rem in need.items():
                    if rem:
                        out[h] &= np.uint8(255^(85<<e))
                    else:
                        count[e] += 1
            constraints.cache_clear()
        return close(out),count

    pop = np.array([u.bit_count() for u in range(256)])
    print("anchor / masks / ordered pair orbits:",n,K,O,flush=True)
    L = np.full((O,K),255,np.uint8)
    for step in range(1,31):
        clock()
        mid = outside(L)
        nxt,P = anchor(mid)
        print("round",step,"outside, joint:",int(pop[mid].sum()),int(pop[nxt].sum()),
              "supported nonedge/edge orbits:",P,"seconds",round(monotonic()-start,1),
              flush=True)
        if not nxt.any() or np.array_equal(nxt,L):
            print("terminal",n,"empty" if not nxt.any() else "nonempty fixed point",flush=True)
            if nxt.any():
                print("surviving guard-pair signatures (degrees, intersection, flags):",
                      [(masks[i].bit_count(),masks[j].bit_count(),
                        (masks[i]&masks[j]).bit_count(),int(np.bitwise_or.reduce(nxt[h])))
                       for h,(i,j) in enumerate(reps) if nxt[h].any()],flush=True)
            break
        L = nxt
    data.cache_clear()
    canon.cache_clear()
    image.cache_clear()
    base.cache_clear()

try:
    for n in (9,10):
        run(n)
except TimeoutError:
    print("time limit; no terminal conclusion for unfinished anchor")
```
