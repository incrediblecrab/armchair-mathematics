```python
from itertools import combinations as comb, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Optimize simultaneous criticality over all of H, not just its matching.
# Reversal exchanges (H,F) with (H^T,F^T), preserving the objective.
V = range(6)
perms = list(permutations(V))
B = [tuple(i for i in V if s >> i & 1) for s in range(64)]
m = np.arange(64, dtype=np.int16)
pc = np.array([len(a) for a in B], dtype=np.int16)
bits = ((m[:,None] >> np.arange(6)) & 1).astype(np.int16)
dels = [(s,4095 ^ sum(1<<i for i in s))
        for k in range(3) for s in comb(range(12),k)]

def rows(es):
    z = [0]*6
    for i,j in es:
        z[i] |= 1<<j
    return tuple(z)

def tr(z):
    return tuple(sum(1<<i for i in V if z[i]>>j&1) for j in V)

@lru_cache(None)
def nb(z):
    t = [0]*64
    for s in range(1,64):
        v = s & -s
        t[s] = t[s^v] | z[v.bit_length()-1]
    return np.array(t,dtype=np.int16)

def forests(f):
    def word(es):
        return sum(1<<(6*i+j) for i,j in es)
    reps,oid = [],{}
    for ed in comb(comb(V,2),f):
        lab = list(V)
        for i,j in ed:
            x,y = lab[i],lab[j]
            if x==y:
                break
            lab = [x if v==y else v for v in lab]
        else:
            for signs in product(range(2),repeat=f):
                es = tuple((j,i) if s else (i,j) for (i,j),s in zip(ed,signs))
                if word(es) not in oid:
                    hi = len(reps)
                    reps.append(es)
                    for p in perms:
                        oid[word((p[i],p[j]) for i,j in es)] = hi
    assert len(oid)=={4:17280,5:41472}[f]
    return reps,[oid[word((j,i) for i,j in es)] for es in reps]

def fcanon(es):
    es = tuple(es)
    cols = sorted({j for i,j in es})
    return min(tuple(sorted(rows((i,p[cols.index(j)]) for i,j in es)))
               for p in permutations(range(len(cols))))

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
                for g in comb(es,3) for r,c in [zip(*g)]):
            ans.add(fcanon(es))
    fs = sorted(ans)
    return fs,[fs.index(fcanon((j,i) for i in V for j in B[F[i]])) for F in fs]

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
    demand = bits @ np.array(r)
    cap = np.array([bits @ np.minimum(c,k) for k in range(7)])
    g = np.ones((64,64),dtype=bool)
    for s in range(1,64):
        k = pc[s]
        g &= cap[k,63]-cap[k,:]+cap[k-pc[m&s],:] >= demand[s]
    return g

def allow(z,v):
    return (capacity(tuple(4-len(B[x]) for x in z),tuple(5-len(B[x]) for x in v))
            & (pc[None,:]<=limit(z)[:,None]) & (pc[:,None]<=limit(v)[None,:]))

def records(es):
    hits = np.zeros((64,64), dtype=np.int16)
    ids = hits.copy()
    for e,(i,j) in enumerate(es):
        a = bits[:,i,None]*bits[None,:,j]
        hits += a
        ids += e*a
    I,J = np.nonzero(hits==1)
    U,W = np.indices((64,64)).reshape(2,-1)
    chunks = []
    for z in range(2,11):
        a = np.flatnonzero(pc[I]+pc[J]==z)
        b = np.flatnonzero(pc[U]+pc[W]==10-z)
        if len(a) and len(b):
            i,j = np.repeat(I[a],len(b)),np.repeat(J[a],len(b))
            u,w = np.tile(U[b],len(a)),np.tile(W[b],len(a))
            sel = (pc[i]+pc[u]>=2) & (pc[i]+pc[u]<=8)
            chunks.append(np.array([ids[i,j],u,j,w,i],dtype=np.uint8)[:,sel])
    return np.concatenate(chunks,axis=1)

@lru_cache(None)
def block(off,z,v):
    A = [[off+6*i+j+1 for j in V] for i in V]
    cs = []
    for T,a,k in ((A,z,4),(list(zip(*A)),v,5)):
        for i in V:
            d = k-len(B[a[i]])
            if not 0<=d<=6:
                return [[]]
            cs.extend([-x for x in g] for g in comb(T[i],d+1))
            cs.extend(list(g) for g in comb(T[i],7-d))
        for s in range(1,64):
            q = min(7-len(B[s]),4+int(nb(a)[s]).bit_count()-len(B[s]))
            if q<=0:
                return [[]]
            if q<=6:
                cs.extend([T[i][j] for i in B[s] for j in js] for js in comb(V,q))
    return cs

def cnf(H,F,rr,ne):
    cs = block(0,F,tr(H))+block(36,tr(F),H)
    cache = {}
    top = 72+ne
    def zero(o,u,j):
        nonlocal top
        key = o,u,j
        if key not in cache:
            top += 1
            cache[key] = top
            cs.extend([-top,-(1+o+6*a+c)] for a in B[u] for c in B[j])
        return cache[key]
    options = [defaultdict(set) for _ in range(ne)]
    for e,u,j,w,i in rr:
        options[e][zero(0,u,j)].add(zero(36,w,i))
    for e,opt in enumerate(options):
        gs = []
        for p,ts in opt.items():
            top += 1
            gs.append(top)
            cs.extend(([-top,p],[-top,*sorted(ts)]))
        cs.append([-(73+e),*gs])
    return cs,top

def reach(A,i,live,skip=None):
    seen = todo = 1<<i
    while todo:
        b = todo & -todo
        i = b.bit_length()-1
        r = A[i]
        if skip and skip[0]==i:
            r &= ~(1<<skip[1])
        add = r & live & ~seen
        todo = (todo^b)|add
        seen |= add
    return seen

def inspect(adj):
    rev = [sum(1<<i for i in range(12) if adj[i]>>j&1) for j in range(12)]
    deg = [(rev[i].bit_count(),adj[i].bit_count()) for i in range(12)]
    assert deg==[(4,3)]*6+[(3,4)]*6
    bad,cert = [],{}
    for s,live in dels:
        x = (live & -live).bit_length()-1
        fwd,back = reach(adj,x,live),reach(rev,x,live)
        if fwd!=live:
            bad.append((fwd,live^fwd))
        if back!=live:
            bad.append((live^back,back))
    if bad:
        return bad,None
    for i in range(12):
        for j in range(12):
            if adj[i]>>j&1:
                for s,live in dels:
                    if i not in s and j not in s:
                        r = reach(adj,i,live,(i,j))
                        if not r>>j&1:
                            cert[i,j] = (s,r)
                            break
    heavy = [(i,j,s,r) for (i,j),(s,r) in cert.items() if i>=6 and j<6]
    sample = dict(out_masks=adj,critical_heavy=heavy,critical_total=len(cert))
    if len(cert)==42:
        sample.update(degrees_in_out=deg,all_arc_cuts=list(cert.items()),
                      forward_reverse=[(s,live,live) for s,live in dels])
    return [],sample

def check(yes,F,H):
    p,t = [tuple(sum(1<<j for j in V if 1+o+6*i+j in yes) for i in V)
           for o in (0,36)]
    q = tr(t)
    a,d = [next(z for z in perms if all(A[i]>>z[i]&1 for i in V))
           for A in (p,q)]
    adj = [sum(1<<j for j in V if i!=j and p[i]>>a[j]&1) |
           sum(1<<(6+j) for j in V if F[i]>>d[j]&1) for i in V]
    adj += [sum(1<<j for j in V if H[i]>>a[j]&1) |
            sum(1<<(6+j) for j in V if i!=j and q[i]>>d[j]&1) for i in V]
    bad,sample = inspect(adj)
    cuts = {tuple(sorted([1+6*i+a[j] for i in B[l&63] for j in B[r&63]] +
                         [37+6*d[j]+i for i in B[l>>6] for j in B[r>>6]]))
            for l,r in bad}
    return cuts,sample

seeds = {4:[38,21,67,176,552,1048,15,2369,2242,1412,2584,1824],
         5:[42,73,304,131,548,2068,149,90,3585,3108,450,1800]}
start = monotonic()
for f in (4,5):
    hs,hd = forests(f)
    fs,fd = ftypes(f)
    assert all(hd[hd[i]]==i for i in range(len(hs)))
    assert all(fd[fd[i]]==i for i in range(len(fs)))
    bad,attainer = inspect(seeds[f])
    assert not bad
    best = len(attainer["critical_heavy"])
    stats = Counter()
    for hi,off in enumerate(hs):
        if hi>hd[hi]:
            continue
        es = tuple(zip(V,V))+off
        H = rows(es)
        if max(x.bit_count() for x in H+tr(H))>4:
            continue
        E,U,J,W,I = records(es)
        for fi,F in enumerate(fs):
            dual = (hd[hi],fd[fi])
            if (hi,fi)>dual:
                continue
            weight = 1+int((hi,fi)!=dual)
            stats["HF_covered"] += weight
            keep = (allow(F,tr(H))[U,J] & allow(tr(F),H)[W,I] & ((nb(F)[U]&W)==0))
            if len(np.unique(E[keep]))<=best:
                stats["individual_bound_orbits"] += 1
                continue
            rr = np.column_stack([v[keep] for v in (E,U,J,W,I)]).tolist()
            cs,top = cnf(H,F,rr,len(es))
            stats["SAT_orbits"] += 1
            with Solver(name="cadical195",bootstrap_with=cs) as sat:
                while best<len(es):
                    goal = best+1
                    card = CardEnc.atleast(lits=list(range(73,73+len(es))),
                                           bound=goal,top_id=top,
                                           encoding=EncType.seqcounter)
                    top = card.nv
                    sat.append_formula(card.clauses)
                    while sat.solve():
                        yes = {v for v in sat.get_model() if v>0}
                        cuts,sample = check(yes,F,H)
                        if cuts:
                            for cut in cuts:
                                sat.add_clause(list(cut))
                            stats["nonstrong_refinements"] += 1
                        else:
                            best = len(sample["critical_heavy"])
                            assert best>=goal
                            attainer = sample
                            print("new maximum attained",f,(hi,fi),best,sample,flush=True)
                            if sample["critical_total"]==42:
                                raise SystemExit
                            break
                    else:
                        break
        if hi%10==0 or monotonic()-start>250:
            print("through",f,hi,"best",best,dict(stats),
                  "seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start>265:
            print("PARTIAL; finished through H class",hi,"attainer",attainer,flush=True)
            raise SystemExit
    assert stats["HF_covered"]=={4:156,5:1577}[f]
    print("EXACT MAX CRITICAL HEAVY ARCS",f,best,"of",6+f,
          dict(stats),"attainer",attainer,flush=True)
    block.cache_clear()
```
