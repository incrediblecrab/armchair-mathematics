```python
from itertools import combinations as comb, permutations as perm, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
from pysat.solvers import Solver

# Check the exclusion without assuming fragment disjointness. Test the six
# matching arcs together before requiring the remaining heavy arcs.
V = range(6)
B = [tuple(i for i in V if s >> i & 1) for s in range(64)]
m = np.arange(64, dtype=np.int16)
b = ((m[:, None] >> np.arange(6)) & 1).astype(np.int16)
pc = b.sum(axis=1).astype(np.int16)
perms = list(perm(V))

def rows(es):
    z = [0]*6
    for i,j in es:
        z[i] |= 1 << j
    return tuple(z)

def tr(z):
    return tuple(sum(1 << i for i in V if z[i] >> j & 1) for j in V)

@lru_cache(None)
def nb(z):
    n = [0]*64
    for s in range(1,64):
        t = s & -s
        n[s] = n[s^t] | z[t.bit_length()-1]
    return np.array(n, dtype=np.int16)

def forests(f):
    seen = set()
    for edges in comb(comb(V,2),f):
        lab = list(V)
        for i,j in edges:
            x,y = lab[i],lab[j]
            if x == y:
                break
            lab = [x if v==y else v for v in lab]
        else:
            for signs in product((0,1), repeat=f):
                es = tuple((j,i) if s else (i,j) for (i,j),s in zip(edges,signs))
                if sum(1 << (6*i+j) for i,j in es) not in seen:
                    orbit = {sum(1 << (6*p[i]+p[j]) for i,j in es) for p in perms}
                    seen.update(orbit)
                    yield tuple(zip(V,V))+es
    assert len(seen)=={4:17280,5:41472}[f]

def ftypes(f):
    def grow(s):
        if len(s)==f:
            yield s
        else:
            for a in range(max(s)+2):
                yield from grow(s+(a,))
    parts = list(grow((0,)))
    ans = set()
    for r,c in product(parts,repeat=2):
        es = tuple(zip(r,c))
        if len(set(es))==f and any(len(set(x))==len(set(y))==3
            for t in comb(es,3) for x,y in [zip(*t)]):
            ans.add(min(tuple(sorted(rows((i,p[j]) for i,j in es)))
                        for p in perm(range(max(c)+1))))
    return sorted(ans)

@lru_cache(None)
def lim(z):
    a = 3+pc[nb(z)]-pc
    a[0] = 6
    for i in V:
        s = m[(m & (1<<i)) != 0]
        a[s] = np.minimum(a[s],a[s^(1<<i)])
    return a

@lru_cache(None)
def capacity(r,c):
    if min(r+c)<0 or max(r+c)>6 or sum(r)!=sum(c):
        return np.zeros((64,64), dtype=bool)
    demand = b @ np.array(r)
    cap = np.array([b @ np.minimum(c,t) for t in range(7)])
    good = np.ones((64,64), dtype=bool)
    for s in range(1,64):
        t = pc[s]
        good &= cap[t,63]-cap[t,:]+cap[t-pc[m & s],:] >= demand[s]
    return good

def allowed(z,v):
    return (capacity(tuple(4-x.bit_count() for x in z),
                     tuple(5-x.bit_count() for x in v))
            & (pc[None,:] <= lim(z)[:,None])
            & (pc[:,None] <= lim(v)[None,:]))

def rectangles(es):
    hits = np.zeros((64,64), dtype=np.int16)
    eid = hits.copy()
    for e,(i,j) in enumerate(es):
        a = b[:,i,None]*b[None,:,j]
        hits += a
        eid += e*a
    I,J = np.nonzero(hits==1)
    U,W = np.indices((64,64)).reshape(2,-1)
    chunks = []
    for k in range(2,11):
        a = np.flatnonzero(pc[I]+pc[J]==k)
        c = np.flatnonzero(pc[U]+pc[W]==10-k)
        if len(a) and len(c):
            i,j = np.repeat(I[a],len(c)),np.repeat(J[a],len(c))
            u,w = np.tile(U[c],len(a)),np.tile(W[c],len(a))
            sel = (pc[i]+pc[u]>=2) & (pc[i]+pc[u]<=8)
            chunks.append(np.array([eid[i,j],u,j,w,i], dtype=np.uint8)[:,sel])
    return np.concatenate(chunks,axis=1)

@lru_cache(None)
def block_cnf(offset,z,v):
    A = [[offset+6*i+j+1 for j in V] for i in V]
    cs = []
    for T,outside,k in ((A,z,4),(list(zip(*A)),v,5)):
        for i in V:
            d = k-outside[i].bit_count()
            if d<0 or d>6:
                return [[]]
            cs.extend([-a for a in x] for x in comb(T[i],d+1))
            cs.extend(list(x) for x in comb(T[i],7-d))
        n = nb(outside)
        for s in range(1,64):
            q = min(7-len(B[s]),4+int(n[s]).bit_count()-len(B[s]))
            if q<=0:
                return [[]]
            cs.extend([T[i][j] for i in B[s] for j in js] for js in comb(V,q))
    return cs

def strength_cuts(p,t,H,F):
    q = tr(t)
    adj = [p[i] | (F[i]<<6) for i in V]+[H[i] | (q[i]<<6) for i in V]
    unions = [0]*4096
    cs = set()
    for s in range(1,4096):
        a = s & -s
        unions[s] = unions[s^a] | adj[a.bit_length()-1]
        k = 10-s.bit_count()
        missing = 4095^unions[s]
        if k<1 or missing.bit_count()<k:
            continue
        for js in comb([j for j in range(12) if missing>>j&1],k):
            cs.add(tuple(sorted(
                [1+6*i+j for i in B[s&63] for j in js if j<6] +
                [37+6*(j-6)+i for i in B[s>>6] for j in js if j>=6])))
    return cs

def direct(p,t,H,F):
    q = tr(t)
    a,d = [next(z for z in perms if all(A[i]>>z[i]&1 for i in V)) for A in (p,q)]
    adj = [sum(1<<j for j in V if i!=j and p[i]>>a[j]&1) |
           sum(1<<(6+j) for j in V if F[i]>>d[j]&1) for i in V]
    adj += [sum(1<<j for j in V if H[i]>>a[j]&1) |
            sum(1<<(6+j) for j in V if j!=i and q[i]>>d[j]&1) for i in V]
    rev = [sum(1<<i for i in range(12) if adj[i]>>j&1) for j in range(12)]
    deg = [(rev[i].bit_count(),adj[i].bit_count()) for i in range(12)]
    assert deg==[(4,3)]*6+[(3,4)]*6
    def reach(A,x,live,skip=None):
        seen = todo = 1<<x
        while todo:
            u = todo & -todo
            i = u.bit_length()-1
            r = A[i]
            if skip and skip[0]==i:
                r &= ~(1<<skip[1])
            add = r & live & ~seen
            todo = (todo^u)|add
            seen |= add
        return seen
    dels = [(s,4095^sum(1<<i for i in s)) for k in range(3)
            for s in comb(range(12),k)]
    checks,cert = [],[]
    for s,live in dels:
        x = (live & -live).bit_length()-1
        fwd,back = reach(adj,x,live),reach(rev,x,live)
        assert fwd==back==live
        checks.append((s,fwd,back))
    for i in range(12):
        for j in range(12):
            if adj[i]>>j&1:
                for s,live in dels:
                    if i in s or j in s:
                        continue
                    seen = reach(adj,i,live,(i,j))
                    if not seen>>j&1:
                        cert.append((i,j,s,seen))
                        break
                else:
                    raise AssertionError(("removable",i,j))
    assert len(cert)==42 and len(checks)==79
    return dict(adj_masks=adj,degrees_in_out=deg,arc_cuts=cert,strength=checks)

def shared(es,F,H,data):
    cs = block_cnf(0,F,tr(H))+block_cnf(36,tr(F),H)
    cache = {}
    top = 72
    def new():
        nonlocal top
        top += 1
        return top
    def zero(off,u,j):
        key = off,u,j
        if key not in cache:
            z = cache[key] = new()
            cs.extend([-z,-(off+6*a+c+1)] for a in B[u] for c in B[j])
        return cache[key]
    options = [defaultdict(set) for _ in es]
    for e,u,j,w,i in data:
        options[e][zero(0,u,j)].add(zero(36,w,i))
    acts = []
    for opt in options:
        acts.append(new())
        groups = []
        for z,vs in opt.items():
            g = new()
            cs.extend(([-g,z],[-g,*sorted(vs)]))
            groups.append(g)
        cs.append([-acts[-1],*groups])
    with Solver(name="cadical195",bootstrap_with=cs) as sat:
        if not sat.solve(assumptions=acts[:6]):
            return "shared_M_impossible",0
        rounds = 0
        while sat.solve(assumptions=acts):
            yes = {v for v in sat.get_model() if v>0}
            p,t = [tuple(sum(1<<j for j in V if off+6*i+j+1 in yes)
                         for i in V) for off in (0,36)]
            cuts = strength_cuts(p,t,H,F)
            if not cuts:
                print("CANDIDATE",direct(p,t,H,F),flush=True)
                return "hit",rounds
            for cut in cuts:
                sat.add_clause(list(cut))
            rounds += 1
        return "shared_H_impossible",rounds

start = monotonic()
for f in (4,5):
    totals = Counter()
    fs = ftypes(f)
    for hi,es in enumerate(forests(f)):
        H = rows(es)
        if max(x.bit_count() for x in H+tr(H))>4:
            totals["degree_impossible_H"] += 1
            continue
        E,U,J,W,I = rectangles(es)
        for fi,F in enumerate(fs):
            keep = (allowed(F,tr(H))[U,J] & allowed(tr(F),H)[W,I]
                    & ((nb(F)[U]&W)==0))
            if len(np.unique(E[keep]))!=len(es):
                totals["missing_individual_H"] += 1
                continue
            data = np.column_stack([a[keep] for a in (E,U,J,W,I)]).tolist()
            outcome,rounds = shared(es,F,H,data)
            totals[outcome] += 1
            totals["strength_refinements"] += rounds
            if outcome=="hit":
                raise SystemExit
        if hi%10==9:
            print("through",f,hi,dict(totals),"elapsed",round(monotonic()-start,1),
                  flush=True)
        if monotonic()-start>265:
            print("stopped after full H class",f,hi,dict(totals),flush=True)
            raise SystemExit
    print("COMPLETE",f,dict(totals),"elapsed",round(monotonic()-start,1),flush=True)
    block_cnf.cache_clear()
```
