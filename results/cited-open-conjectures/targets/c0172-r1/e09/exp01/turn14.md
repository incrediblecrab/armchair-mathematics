```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from time import monotonic
import networkx as nx
from pysat.solvers import Minisat22

# A repeated public tip splits a face of H into sectors. Instead of requiring
# the whole public word to work, retain its equality pattern on each sector.
# Color the exterior parts separately, then permute each part to an accepted
# joint assignment. The parts intersect only at their displayed public tips.
@lru_cache(None)
def words(k,ncol):
    if not k:
        return ((),)
    return tuple(w+(c,) for w in words(k-1,ncol)
                 for c in range(min(ncol,max(w,default=-1)+2)))

def bits(m):
    while m:
        b = m&-m
        yield b.bit_length()-1
        m ^= b

def canon(w):
    names = {}
    return tuple(names.setdefault(v,len(names)) for v in w)

def cycle(w):
    return min(t[i:]+t[:i] for t in (w,w[::-1]) for i in range(len(t)))

def layouts(N,P):
    n = len(N)
    owners = tuple(v for v,ps in enumerate(P) for _ in ps)
    rows = []
    for v in range(n):
        ns = N[v]+tuple(n+i for i in P[v])
        rows.append((ns,) if len(N[v])==1 else
                    tuple((ns[0],)+t for t in permutations(ns[1:])))
    ans = set()
    for seq in product(*rows):
        R = seq+tuple((v,) for v in owners)
        darts = {(u,v) for u,ns in enumerate(R) for v in ns}
        fo,nf = [],0
        while darts:
            u,v = next(iter(darts))
            f = []
            while (u,v) in darts:
                darts.remove((u,v))
                if v>=n:
                    f.append(v-n)
                ns = R[v]
                u,v = v,ns[(ns.index(u)+1)%len(ns)]
            nf += 1
            if f:
                fo.append(cycle(tuple(f)))
        if len(R)-sum(map(len,R))//2+nf==2:
            ans.add(tuple(sorted(fo)))
    return sorted(ans)

@lru_cache(None)
def divisions(k):
    opts = []
    for t in words(k,k):
        if any(t[a]==t[c] and t[b]==t[d] and t[a]!=t[b]
               for a,b,c,d in combinations(range(k),4)):
            continue
        occ = [[i for i in range(k) if t[i]==v] for v in range(max(t)+1)]
        prev = {v:group[j-1] for group in occ for j,v in enumerate(group)}
        todo = set(range(k))
        regions = []
        while todo:
            i = min(todo)
            f = []
            while i in todo:
                todo.remove(i)
                f.append(occ[t[i]][0])
                i = prev[(i+1)%k]
            assert len(f)==len(set(f))
            regions.append(tuple(f))
        # The bipartite incidence graph of tips and regions is a tree.
        assert len(regions)+len(occ)==k+1
        eq = tuple((group[0],i) for group in occ for i in group[1:])
        opts.append((eq,regions))
    return opts

@lru_cache(None)
def dissections(a,b):
    if a+1==b:
        return ((),)
    ds = []
    for k in range(1,b-a):
        for mid in combinations(range(a+1,b),k):
            idx = (a,*mid,b)
            for sub in product(*(dissections(i,j) for i,j in zip(idx,idx[1:]))):
                ds.append((idx,)+sum(sub,()))
    return tuple(ds)

def analyze(G):
    N = [tuple(G[v]) for v in range(len(G))]
    P,z = [],0
    for ns in N:
        d = max(0,3-len(ns))
        P.append(tuple(range(z,z+d)))
        z += d
    x = lambda v,c: 1+4*v+c
    cnf = []
    for v,ns in enumerate(N):
        cnf.append([x(v,c) for c in range(4)])
        cnf.extend([-x(v,a),-x(v,b)] for a,b in combinations(range(4),2))
        d = min(3,len(ns))
        if d>=2:
            cnf.extend([x(u,c) for u in ns for c in range(4) if c not in S]
                       for S in combinations(range(4),d-1))
    W = tuple(w for w in words(z,4) if all(len({w[i] for i in ps})==len(ps) for ps in P))
    allw = (1<<len(W))-1
    three = sum(1<<j for j,w in enumerate(W) if len(set(w))<=3)
    bad = 0
    def test(j,s):
        w = W[j]
        if not s.solve(assumptions=[-x(u,w[i]) for v,ps in enumerate(P) for i in ps for u in N[v]]):
            return 1<<j
        pos = set(s.get_model())
        c = [next(a for a in range(4) if x(v,a) in pos) for v in range(len(N))]
        assert all(len({c[u] for u in ns}|{w[i] for i in ps})>=3 for ns,ps in zip(N,P))
        return 0
    with Minisat22(bootstrap_with=cnf) as s:
        for j in bits(three):
            bad |= test(j,s)
        if not bad:
            return Counter(hub_universal=1),None
        for j in bits(allw^three):
            bad |= test(j,s)
    eq = {(i,j):sum(1<<h for h,w in enumerate(W) if w[i]==w[j])
          for i,j in combinations(range(z),2)}
    def equal(i,j):
        return eq[min(i,j),max(i,j)]
    @lru_cache(None)
    def cellmask(f):
        ans = allw
        for i,v in enumerate(f):
            ans &= ~equal(f[i-1],v)
        if len(f)>3:
            ans &= sum(1<<j for j,w in enumerate(W) if len({w[v] for v in f})<=3)
        return ans
    @lru_cache(None)
    def caps(f):
        if len(f)<=3:
            return (allw,)
        masks = set()
        for d in dissections(0,len(f)-1):
            t = allw
            for cell in d:
                t &= cellmask(tuple(f[i] for i in cell))
            masks.add(t)
        return tuple(masks)
    def options(f):
        out = []
        for same,regs in divisions(len(f)):
            eligible = allw
            for i,j in same:
                eligible &= equal(f[i],f[j])
            if not eligible:
                continue
            regions = tuple(tuple(f[v] for v in r) for r in regs)
            for r in regions:
                if len(r)>1:
                    for i,v in enumerate(r):
                        eligible &= ~equal(r[i-1],v)
            assert eligible
            out.append((eligible,regions,same))
        return out
    stats,first = Counter(hard_cores=1),None
    for faces in layouts(N,P):
        stats["layouts"] += 1
        for row in product(*(options(f) for f in faces)):
            eligible = allw
            regions = []
            for t,rs,_ in row:
                eligible &= t
                regions.extend(rs)
            assert eligible
            stats["topologies"] += 1
            B = eligible&bad
            if not B:
                stats["perimeter"] += 1
                continue
            pairs = {tuple(sorted(pair)) for r in regions for pair in combinations(r,2)}
            pending,fail = B,0
            while pending:
                j = (pending&-pending).bit_length()-1
                w = W[j]
                match = eligible
                for a,b in pairs:
                    t = eq[a,b]
                    match &= t if w[a]==w[b] else ~t
                assert match>>j&1
                if not match&~bad:
                    fail |= 1<<j
                pending &= ~match
            if not fail:
                stats["sector_permutations"] += 1
                continue
            remainders = {fail}
            for r in regions:
                if len(r)>3:
                    remainders = {a&t for a in remainders for t in caps(r)}
                    if 0 in remainders:
                        break
            if 0 in remainders:
                stats["sector_dissections"] += 1
            else:
                stats["unsettled"] += 1
                if first is None:
                    first = dict(edges=sorted(G.edges()),P=P,faces=faces,
                        same=[v[2] for v in row],regions=regions,
                        failed_joint_words=[W[i] for i in bits(fail)][:12])
    return stats,first

start = monotonic()
for n in (5,6,7):
    total,examples,done = Counter(),[],0
    for G in nx.graph_atlas_g():
        if len(G)!=n or not nx.is_connected(G) or not nx.check_planarity(G)[0]:
            continue
        st,ex = analyze(G)
        total.update(st)
        done += 1
        if ex:
            total["unsettled_cores"] += 1
            if len(examples)<4:
                examples.append(ex)
        if monotonic()-start>190:
            break
    print("ORDER",n,"ANALYZED",done,"RESULTS",dict(total),
          "FIRST_UNSETTLED",examples,flush=True)
    if monotonic()-start>190:
        break
```
