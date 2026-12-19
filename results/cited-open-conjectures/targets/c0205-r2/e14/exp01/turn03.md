```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
from pysat.solvers import Solver

# Enumerate, screen and solve in one process; no files from earlier runs.
V = range(6)
B = [[i for i in V if s >> i & 1] for s in range(64)]
m = np.arange(64, dtype=np.int16)
bits = ((m[:, None] >> np.arange(6)) & 1).astype(np.int16)
pc = bits.sum(axis=1).astype(np.int16)
perms = list(permutations(V))

def rows(es):
    z = [0]*6
    for i,j in es:
        z[i] |= 1 << j
    return tuple(z)

def tr(z):
    return tuple(sum(1 << i for i in V if z[i] >> j & 1) for j in V)

@lru_cache(None)
def neighborhoods(z):
    n = [0]*64
    for s in range(1,64):
        b = s & -s
        n[s] = n[s^b] | z[b.bit_length()-1]
    return np.array(n, dtype=np.int16)

def forests(f):
    seen = set()
    for edges in combinations(combinations(V,2), f):
        labels = list(V)
        for i,j in edges:
            a,b = labels[i],labels[j]
            if a == b:
                break
            labels = [a if t == b else t for t in labels]
        else:
            for signs in product(range(2),repeat=f):
                arcs = tuple((j,i) if s else (i,j)
                             for (i,j),s in zip(edges,signs))
                if sum(1 << (6*i+j) for i,j in arcs) in seen:
                    continue
                orbit = {sum(1 << (6*p[i]+p[j]) for i,j in arcs) for p in perms}
                seen.update(orbit)
                yield tuple((i,i) for i in V)+arcs,len(orbit)
    assert len(seen) == {4:17280,5:41472}[f]

def ftypes(f):
    def grow(s):
        if len(s) == f:
            yield s
        else:
            for i in range(max(s)+2):
                yield from grow(s+(i,))
    parts = list(grow((0,)))
    ans = set()
    for r,c in product(parts,repeat=2):
        es = tuple(zip(r,c))
        if len(set(es)) != f or not any(
                len({i for i,j in g}) == len({j for i,j in g}) == 3
                for g in combinations(es,3)):
            continue
        ans.add(min(tuple(sorted(rows((i,p[j]) for i,j in es)))
                    for p in permutations(range(max(c)+1))))
    return sorted(ans)

@lru_cache(None)
def limit(z):
    a = (3+pc[neighborhoods(z)]-pc).copy()
    a[0] = 6
    for i in V:
        s = m[(m & (1<<i)) != 0]
        a[s] = np.minimum(a[s],a[s^(1<<i)])
    return a

@lru_cache(None)
def margin(r,c):
    if min(r+c)<0 or max(r+c)>6 or sum(r)!=sum(c):
        return np.zeros((64,64),dtype=bool)
    demand = bits @ np.array(r)
    cap = np.array([bits @ np.minimum(c,t) for t in range(7)])
    good = np.ones((64,64),dtype=bool)
    for a in range(1,64):
        t = pc[a]
        good &= cap[t,63]-cap[t,:]+cap[t-pc[m & a],:] >= demand[a]
    return good

def block_ok(z,v):
    return (margin(tuple(4-a.bit_count() for a in z),
                   tuple(5-b.bit_count() for b in v))
            & (pc[None,:] <= limit(z)[:,None])
            & (pc[:,None] <= limit(v)[None,:]))

def skeleton_rects(es):
    hits = np.zeros((64,64),dtype=np.int16)
    eid = hits.copy()
    for e,(i,j) in enumerate(es):
        a = bits[:,i,None]*bits[None,:,j]
        hits += a
        eid += e*a
    I,J = np.nonzero(hits == 1)
    U,W = np.indices((64,64)).reshape(2,-1)
    chunks = []
    for t in range(2,11):
        ab = np.flatnonzero(pc[I]+pc[J] == t)
        cd = np.flatnonzero(pc[U]+pc[W] == 10-t)
        if not len(ab) or not len(cd):
            continue
        i,j = np.repeat(I[ab],len(cd)),np.repeat(J[ab],len(cd))
        u,w = np.tile(U[cd],len(ab)),np.tile(W[cd],len(ab))
        good = (pc[i]+pc[u]>=2) & (pc[i]+pc[u]<=8)
        chunks.append(np.array([eid[i,j],i,j,u,w],dtype=np.uint8)[:,good])
    return np.concatenate(chunks,axis=1)

def disjoint(opts):
    opts = sorted((tuple(sorted(s,key=int.bit_count)) for s in opts),key=len)
    @lru_cache(None)
    def visit(i,used):
        return i==len(opts) or any(visit(i+1,used|a)
                                   for a in opts[i] if not used & a)
    return visit(0,0)

def incident_ok(es,e,i,j,u,w):
    for side,shore in ((1,(i.astype(np.int16)<<6)|u),
                       (0,(w.astype(np.int16)<<6)|j)):
        for v in V:
            group = [k for k,a in enumerate(es) if a[side]==v]
            if len(group)>1 and not disjoint(
                    [np.unique(shore[e==k]).tolist() for k in group]):
                return False
    return True

def exact(cs,vs,k):
    if not 0<=k<=len(vs):
        cs.append([])
    else:
        cs.extend([-v for v in a] for a in combinations(vs,k+1))
        cs.extend(list(a) for a in combinations(vs,len(vs)-k+1))

def block_cnf(cs,A,z,v):
    AT = list(zip(*A))
    for i in V:
        exact(cs,A[i],4-z[i].bit_count())
        exact(cs,AT[i],5-v[i].bit_count())
    for T,outside in ((A,z),(AT,v)):
        n = neighborhoods(outside)
        for u in range(1,64):
            # Internal Hall and full-matrix expansion for single-block row sets.
            k = min(7-len(B[u]),4+int(n[u]).bit_count()-len(B[u]))
            if k<=0:
                cs.append([])
            elif k<=6:
                cs.extend([T[a][b] for a in B[u] for b in js]
                          for js in combinations(V,k))

def setup(es,F,data):
    H = rows(es)
    P = [[6*i+j+1 for j in V] for i in V]
    T = [[6*i+j+37 for j in V] for i in V]
    cs = []
    block_cnf(cs,P,F,tr(H))
    block_cnf(cs,T,tr(F),H)
    top = 72
    def new():
        nonlocal top
        top += 1
        return top
    cache = {}
    def zero(side,u,j):
        key = (side,u,j)
        if key not in cache:
            z = cache[key] = new()
            A = (P,T)[side]
            cs.extend([-z,-A[a][b]] for a in B[u] for b in B[j])
        return cache[key]
    options = [defaultdict(set) for _ in es]
    for e,i,j,u,w in data:
        options[e][zero(0,u,j)].add(zero(1,w,i))
    acts = []
    for opts in options:
        acts.append(new())
        groups = []
        for p,ts in opts.items():
            g = new()
            cs.extend(([-g,p],[-g,*sorted(ts)]))
            groups.append(g)
        cs.append([-acts[-1],*groups])
    return cs,acts,H,P,T

def bad_cuts(p,t,F,H,P,T):
    q = tr(t)
    adj = [p[i] | (F[i]<<6) for i in V]+[H[i] | (q[i]<<6) for i in V]
    n = [0]*4096
    cuts = set()
    for l in range(1,4096):
        b = l & -l
        n[l] = n[l^b] | adj[b.bit_length()-1]
        k = 10-l.bit_count()
        missing = 4095 ^ n[l]
        if k<1 or missing.bit_count()<k:
            continue
        for js in combinations([j for j in range(12) if missing>>j&1],k):
            cuts.add(tuple(sorted(
                [P[i][j] for i in B[l&63] for j in js if j<6] +
                [T[j-6][i] for i in B[l>>6] for j in js if j>=6])))
    return cuts

def direct(p,t,F,H):
    q = tr(t)
    a,b = [next(z for z in perms if all(A[i]>>z[i]&1 for i in V))
           for A in (p,q)]
    adj = [sum(1<<j for j in V if j!=i and p[i]>>a[j]&1) |
           sum(1<<(6+j) for j in V if F[i]>>b[j]&1) for i in V]
    adj += [sum(1<<j for j in V if H[i]>>a[j]&1) |
            sum(1<<(6+j) for j in V if j!=i and q[i]>>b[j]&1) for i in V]
    rev = [sum(1<<i for i in range(12) if adj[i]>>j&1) for j in range(12)]
    deg = [(rev[i].bit_count(),adj[i].bit_count()) for i in range(12)]
    assert deg == [(4,3)]*6+[(3,4)]*6
    def reach(A,i,live,skip=None):
        seen = todo = 1<<i
        while todo:
            b = todo & -todo
            u = b.bit_length()-1
            r = A[u]
            if skip and skip[0]==u:
                r &= ~(1<<skip[1])
            add = r & live & ~seen
            todo = (todo^b)|add
            seen |= add
        return seen
    dels = [(s,4095^sum(1<<v for v in s))
            for k in range(3) for s in combinations(range(12),k)]
    checks,cert = [],[]
    for s,live in dels:
        root = (live & -live).bit_length()-1
        fwd,back = reach(adj,root,live),reach(rev,root,live)
        assert fwd==back==live
        checks.append((s,fwd,back))
    for u in range(12):
        for v in range(12):
            if adj[u]>>v&1:
                for s,live in dels:
                    if u not in s and v not in s:
                        seen = reach(adj,u,live,(u,v))
                        if not seen>>v&1:
                            cert.append((u,v,s,seen))
                            break
                else:
                    raise AssertionError(("removable",u,v))
    assert len(cert)==42 and len(checks)==79
    return dict(adj_masks=adj,degrees_in_out=deg,forward_reverse=checks,
                arc_separator_reached=cert)

def solve(es,F,data):
    cs,acts,H,P,T = setup(es,F,data)
    refinements = 0
    with Solver(name='g4',bootstrap_with=cs) as sat:
        while sat.solve(assumptions=acts):
            yes = {v for v in sat.get_model() if v>0}
            p,t = [tuple(sum(1<<j for j in V if A[i][j] in yes) for i in V)
                   for A in (P,T)]
            cuts = bad_cuts(p,t,F,H,P,T)
            if not cuts:
                return dict(candidate=direct(p,t,F,H))
            for cut in cuts:
                sat.add_clause(list(cut))
            refinements += 1
        core = list(sat.get_core() or [])
        for a in core[:]:
            if not sat.solve(assumptions=[v for v in core if v!=a]):
                core.remove(a)
        return dict(unsat=True,core_arcs=[es[acts.index(v)] for v in core],
                    strength_refinements=refinements)

todo = []
for f in (4,5):
    count = Counter()
    fs = ftypes(f)
    for hi,(es,orbit) in enumerate(forests(f)):
        count["H_orbits"] += 1
        count["H_labeled"] += orbit
        H = rows(es)
        if max(x.bit_count() for x in H+tr(H))>4:
            count["degree_impossible_H"] += 1
            continue
        E,I,J,U,W = skeleton_rects(es)
        for fi,F in enumerate(fs):
            keep = (block_ok(F,tr(H))[U,J] & block_ok(tr(F),H)[W,I]
                    & ((neighborhoods(F)[U] & W)==0))
            data = [a[keep] for a in (E,I,J,U,W)]
            if len(np.unique(data[0])) != len(es):
                count["missing_witness"] += 1
            elif not incident_ok(es,*data):
                count["incident_failure"] += 1
            else:
                name = (f,hi,fi)
                records = np.stack(data,axis=1).tolist()
                todo.append((name,es,F,records))
                count["survive"] += 1
                print("survivor",name,"H-M",es[6:],"F",F,
                      "orbit",orbit,"records",len(records),flush=True)
    print("screen",f,dict(count),flush=True)
assert len(todo)==7
for name,es,F,data in todo:
    tic = monotonic()
    result = solve(es,F,data)
    print("shared completion",name,result,"sec",round(monotonic()-tic,2),flush=True)
    if "candidate" in result:
        break
```
