```python
from itertools import combinations as choose, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
from pysat.solvers import Solver

# Stronger test: maximize the number of critical arcs of M over *all*
# strong completions, without requiring even one witness for H minus M.
V = range(6)
perms = list(permutations(V))
B = [tuple(i for i in V if s >> i & 1) for s in range(64)]
m = np.arange(64, dtype=np.int16)
pc = np.array([len(x) for x in B], dtype=np.int16)
b = ((m[:,None] >> np.arange(6)) & 1).astype(np.int16)
Dels = [s for k in range(3) for s in choose(range(12),k)]

def rows(es):
    z = [0]*6
    for i,j in es:
        z[i] |= 1<<j
    return tuple(z)

def tr(z):
    return tuple(sum(1<<i for i in V if z[i]>>j&1) for j in V)

@lru_cache(maxsize=4096)
def nb(z):
    n = [0]*64
    for s in range(1,64):
        v = s & -s
        n[s] = n[s^v] | z[v.bit_length()-1]
    return np.array(n,dtype=np.int16)

def forests(f):
    seen = set()
    for ed in choose(choose(V,2),f):
        lab = list(V)
        for i,j in ed:
            x,y = lab[i],lab[j]
            if x==y:
                break
            lab = [x if v==y else v for v in lab]
        else:
            for signs in product(range(2),repeat=f):
                es = tuple((j,i) if s else (i,j) for (i,j),s in zip(ed,signs))
                if sum(1<<(6*i+j) for i,j in es) not in seen:
                    orbit = {sum(1<<(6*p[i]+p[j]) for i,j in es) for p in perms}
                    seen.update(orbit)
                    yield es
    assert len(seen)=={4:17280,5:41472}[f]

def ftypes(f):
    def grow(s):
        if len(s)==f:
            yield s
        else:
            for i in range(max(s)+2):
                yield from grow(s+(i,))
    parts = list(grow((0,)))
    ans = set()
    for x,y in product(parts,repeat=2):
        es = tuple(zip(x,y))
        if len(set(es))==f and any(len(set(r))==len(set(c))==3
                for t in choose(es,3) for r,c in [zip(*t)]):
            ans.add(min(tuple(sorted(rows((i,p[j]) for i,j in es)))
                        for p in permutations(range(max(y)+1))))
    return sorted(ans)

def records(off):
    # M has exactly one exit, and the other fixed heavy arcs have none.
    inter = m[:,None] & m[None,:]
    I,J = np.nonzero((pc[inter]==1) & ((nb(off)[:,None] & m[None,:])==0))
    us,ws = np.indices((64,64)).reshape(2,-1)
    chunks = []
    for z in range(2,11):
        a = np.flatnonzero(pc[I]+pc[J]==z)
        b0 = np.flatnonzero(pc[us]+pc[ws]==10-z)
        if len(a) and len(b0):
            i,j = np.repeat(I[a],len(b0)),np.repeat(J[a],len(b0))
            u,w = np.tile(us[b0],len(a)),np.tile(ws[b0],len(a))
            sel = (pc[i]+pc[u]>=2) & (pc[i]+pc[u]<=8)
            e = pc[(i & j)-1]
            chunks.append(np.array([e,u,j,w,i],dtype=np.uint8)[:,sel])
    return np.concatenate(chunks,axis=1)

@lru_cache(None)
def limit(z):
    a = 3+pc[nb(z)]-pc
    a[0] = 6
    for j in V:
        s = m[(m & (1<<j))!=0]
        a[s] = np.minimum(a[s],a[s^(1<<j)])
    return a

@lru_cache(None)
def capacity(r,c):
    demand = b @ np.array(r)
    cap = np.array([b @ np.minimum(c,k) for k in range(7)])
    good = np.ones((64,64),dtype=bool)
    for s in range(1,64):
        t = pc[s]
        good &= cap[t,63]-cap[t,:]+cap[t-pc[m&s],:] >= demand[s]
    return good

def allowed(z,v):
    return (capacity(tuple(4-x.bit_count() for x in z),
                     tuple(5-x.bit_count() for x in v))
            & (pc[None,:]<=limit(z)[:,None]) & (pc[:,None]<=limit(v)[None,:]))

@lru_cache(None)
def block(offset,z,v):
    A = [[offset+6*i+j+1 for j in V] for i in V]
    cs = []
    for T,a,k in ((A,z,4),(list(zip(*A)),v,5)):
        for i in V:
            d = k-a[i].bit_count()
            if not 0<=d<=6:
                return [[]]
            cs.extend([-x for x in g] for g in choose(T[i],d+1))
            cs.extend(list(g) for g in choose(T[i],7-d))
        for s in range(1,64):
            q = min(7-len(B[s]),4+int(nb(a)[s]).bit_count()-len(B[s]))
            if q<=0:
                return [[]]
            if q<=6:
                cs.extend([T[i][j] for i in B[s] for j in js]
                          for js in choose(V,q))
    return cs

def cnf(H,F,rr):
    cs = block(0,F,tr(H))+block(36,tr(F),H)
    top = 78
    cache = {}
    def zero(o,u,j):
        nonlocal top
        key = o,u,j
        if key not in cache:
            top += 1
            cache[key] = top
            cs.extend([-top,-(1+o+6*a+c)] for a in B[u] for c in B[j])
        return cache[key]
    options = [defaultdict(set) for _ in V]
    for e,u,j,w,i in rr:
        options[e][zero(0,u,j)].add(zero(36,w,i))
    for e,opt in enumerate(options):
        gs = []
        for p,ts in opt.items():
            top += 1
            gs.append(top)
            cs.extend(([-top,p],[-top,*sorted(ts)]))
        cs.append([-(73+e),*gs])
    return cs

def check(p,t,H,F):
    q = tr(t)
    a,d = [next(z for z in perms if all(A[i]>>z[i]&1 for i in V))
           for A in (p,q)]
    adj = [sum(1<<j for j in V if i!=j and p[i]>>a[j]&1) |
           sum(1<<(6+j) for j in V if F[i]>>d[j]&1) for i in V]
    adj += [sum(1<<j for j in V if H[i]>>a[j]&1) |
            sum(1<<(6+j) for j in V if i!=j and q[i]>>d[j]&1) for i in V]
    rev = [sum(1<<i for i in range(12) if adj[i]>>j&1) for j in range(12)]
    deg = [(rev[i].bit_count(),adj[i].bit_count()) for i in range(12)]
    assert deg==[(4,3)]*6+[(3,4)]*6
    def reach(A,i,live,skip=None):
        seen = todo = 1<<i
        while todo:
            b0 = todo & -todo
            i = b0.bit_length()-1
            r = A[i]
            if skip and skip[0]==i:
                r &= ~(1<<skip[1])
            add = r & live & ~seen
            todo = (todo^b0)|add
            seen |= add
        return seen
    def learn(l,r):
        return tuple(sorted([1+6*i+a[j] for i in B[l&63] for j in B[r&63]] +
                            [37+6*d[j]+i for i in B[l>>6] for j in B[r>>6]]))
    cuts = set()
    deletions = [(s,4095^sum(1<<i for i in s)) for s in Dels]
    for s,live in deletions:
        i = (live & -live).bit_length()-1
        fwd = reach(adj,i,live)
        back = reach(rev,i,live)
        if fwd!=live:
            cuts.add(learn(fwd,live^fwd))
        if back!=live:
            cuts.add(learn(live^back,back))
    if cuts:
        return cuts,None
    cert = {}
    for i in range(12):
        for j in range(12):
            if adj[i]>>j&1:
                for s,live in deletions:
                    if i in s or j in s:
                        continue
                    reached = reach(adj,i,live,(i,j))
                    if not reached>>j&1:
                        cert[(i,j)] = (s,reached)
                        break
    M = [(6+i,a.index(i)) for i in V]
    mc = [(u,v,*cert[u,v]) for u,v in M if (u,v) in cert]
    sample = dict(out_masks=adj,M=M,matching_witnesses=mc,
                  critical_arcs=len(cert),strong_deletions=len(deletions))
    if len(cert)==42:
        sample.update(degrees_in_out=deg,all_arc_cuts=list(cert.items()),
                      reachability=[(s,live,live) for s,live in deletions])
    return set(),sample

start = monotonic()
for f in (4,5):
    best = -1
    stats = Counter()
    best_example = None
    fs = ftypes(f)
    for hi,es in enumerate(forests(f)):
        off = rows(es)
        H = tuple(x | (1<<i) for i,x in enumerate(off))
        if max(x.bit_count() for x in H+tr(H))>4:
            stats["degree_impossible_H"] += 1
            continue
        E,U,J,W,I = records(off)
        for fi,F in enumerate(fs):
            stats["degree_possible_HF"] += 1
            keep = (allowed(F,tr(H))[U,J] & allowed(tr(F),H)[W,I]
                    & ((nb(F)[U] & W)==0))
            if len(np.unique(E[keep]))<=best:
                stats["bounded_by_individual_M"] += 1
                continue
            rr = np.column_stack([v[keep] for v in (E,U,J,W,I)]).tolist()
            with Solver(name="cadical195",bootstrap_with=cnf(H,F,rr)) as sat:
                while best<6:
                    goal = best+1
                    for g in choose(range(73,79),7-goal):
                        sat.add_clause(list(g))
                    while sat.solve():
                        yes = {v for v in sat.get_model() if v>0}
                        p,t = [tuple(sum(1<<j for j in V if 1+o+6*i+j in yes)
                                     for i in V) for o in (0,36)]
                        cuts,sample = check(p,t,H,F)
                        if cuts:
                            for cut in cuts:
                                sat.add_clause(list(cut))
                            stats["nonstrong_refinements"] += 1
                        else:
                            best = len(sample["matching_witnesses"])
                            assert best>=goal
                            best_example = sample
                            print("new maximum attained",f,(hi,fi),best,sample,flush=True)
                            if sample["critical_arcs"]==42:
                                raise SystemExit
                            break
                    else:
                        stats["bounded_by_SAT"] += 1
                        break
        if hi%15==14:
            print("through",f,hi,"best",best,dict(stats),
                  "seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start>265:
            print("partial through class",f,hi,"best attained",best,dict(stats),flush=True)
            raise SystemExit
    print("EXACT MAX CRITICAL MATCHING ARCS",f,best,dict(stats),
          "attainer",best_example,flush=True)
    block.cache_clear()
```
