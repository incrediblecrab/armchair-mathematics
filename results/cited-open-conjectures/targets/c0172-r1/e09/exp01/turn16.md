```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from time import monotonic
import networkx as nx
from pysat.solvers import Minisat22

# Revisit the 451 unresolved order-seven topologies. Test actual planar caps:
# a polygon dissection in which a cell may contain one hub, two adjacent hubs,
# or three mutually adjacent hubs. Only new cap types use the last two options.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

@lru_cache(None)
def words(k,ncol):
    if not k:
        return ((),)
    return tuple(w+(c,) for w in words(k-1,ncol)
                 for c in range(min(ncol,max(w,default=-1)+2)))

def canon(w):
    names = {}
    return tuple(names.setdefault(v,len(names)) for v in w)

def cycle(w):
    return min(t[i:]+t[:i] for t in (w,w[::-1]) for i in range(len(t)))

def layouts(N,P):
    n = len(N)
    owner = tuple(v for v,ps in enumerate(P) for _ in ps)
    rows = []
    for v in range(n):
        ns = N[v]+tuple(n+j for j in P[v])
        rows.append((ns,) if len(N[v])==1 else
                    tuple((ns[0],)+t for t in permutations(ns[1:])))
    ans = set()
    for seq in product(*rows):
        R = seq+tuple((v,) for v in owner)
        darts = {(v,u) for v,ns in enumerate(R) for u in ns}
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
        occ = [tuple(i for i in range(k) if t[i]==v) for v in range(max(t)+1)]
        prev = {v:group[j-1] for group in occ for j,v in enumerate(group)}
        todo,regs = set(range(k)), []
        while todo:
            i = min(todo)
            f = []
            while i in todo:
                todo.remove(i)
                f.append(occ[t[i]][0])
                i = prev[(i+1)%k]
            assert len(f)==len(set(f))
            regs.append(tuple(f))
        assert len(regs)+len(occ)==k+1
        opts.append((occ,regs))
    return opts

@lru_cache(None)
def ds(a,b):
    if a+1==b:
        return ((),)
    D = []
    for k in range(1,b-a):
        for mid in combinations(range(a+1,b),k):
            idx = (a,*mid,b)
            for sub in product(*(ds(i,j) for i,j in zip(idx,idx[1:]))):
                D.append((idx,)+sum(sub,()))
    return tuple(D)

def minimal(S):
    out = []
    for m in sorted(set(S),key=int.bit_count):
        if not any((t&m)==t for t in out):
            out.append(m)
    return tuple(out)

@lru_cache(None)
def cell_options(k,rich):
    W = tuple(w for w in words(k,4) if all(w[i-1]!=w[i] for i in range(k)))
    opts = [{w for w in W if len(set(w))<=3}]
    if rich and k>=4:
        for i,j in combinations(range(k),2):
            if 2<=j-i<=k-2:
                S = set()
                for w in W:
                    A = set(range(4))-set(w[i:j+1])
                    B = set(range(4))-set(w[j:]+w[:i+1])
                    if any(x!=y for x in A for y in B):
                        S.add(w)
                opts.append(S)
        for i,j,l in combinations(range(k),3):
            S = set()
            for w in W:
                arcs = (w[i:j+1],w[j:l+1],w[l:]+w[:i+1])
                allowed = [set(range(4))-set(arc) for arc in arcs]
                if any(len({a,b,c})==3 for a,b,c in product(*allowed)):
                    S.add(w)
            opts.append(S)
    assert all(opts)
    return tuple(set(map(frozenset,opts)))

@lru_cache(None)
def cover_region(B,rich):
    # Return inclusion-minimal sets of remaining bad pattern indices.
    k = len(B[0])
    allb = (1<<len(B))-1
    cells = {}
    result = set()
    for d in ds(0,k-1):
        poss = (allb,)
        for f in d:
            if f not in cells:
                fw = [canon(w[i] for i in f) for w in B]
                cells[f] = minimal(sum(1<<j for j,w in enumerate(fw) if w in L)
                                   for L in cell_options(len(f),rich))
            poss = minimal(i&j for i in poss for j in cells[f])
            if poss==(0,):
                return (0,)
        result.update(poss)
    return minimal(result)

def analyze(G):
    N = [tuple(G[v]) for v in range(len(G))]
    P,owner = [],[]
    for v,ns in enumerate(N):
        z = len(owner)
        owner.extend([v]*max(0,3-len(ns)))
        P.append(tuple(range(z,len(owner))))
    z = len(owner)
    x = lambda v,c: 1+4*v+c
    cnf = []
    for v,ns in enumerate(N):
        cnf.append([x(v,c) for c in range(4)])
        cnf.extend([-x(v,a),-x(v,b)] for a,b in combinations(range(4),2))
        d = min(3,len(ns))
        if d>=2:
            cnf.extend([x(u,c) for u in ns for c in range(4) if c not in S]
                       for S in combinations(range(4),d-1))
    with Minisat22(bootstrap_with=cnf) as s:
        def passes(w):
            lits = [-x(u,w[i]) for v,ps in enumerate(P) for i in ps for u in N[v]]
            if not s.solve(assumptions=lits):
                return False
            pos = set(s.get_model())
            c = [next(a for a in range(4) if x(v,a) in pos) for v in range(len(N))]
            assert all(len({c[u] for u in ns}|{w[i] for i in ps})>=3 for ns,ps in zip(N,P))
            return True
        legal = lambda w: all(len(ps)<2 or w[ps[0]]!=w[ps[1]] for ps in P)
        bad3 = {w for w in words(z,3) if legal(w) and not passes(w)}
        if not bad3:
            return Counter(hub=1),Counter()
        W = tuple(w for w in words(z,4) if legal(w))
        bad = sum(1<<i for i,w in enumerate(W)
                  if w in bad3 or (len(set(w))==4 and not passes(w)))
    allw = (1<<len(W))-1
    eq = {(a,b):sum(1<<i for i,w in enumerate(W) if w[a]==w[b])
          for a,b in combinations(range(z),2)}
    def equal(a,b):
        return eq[min(a,b),max(a,b)]
    def options(f):
        ans = []
        for occ,regs in divisions(len(f)):
            eligible = allw
            for group in occ:
                for i in group[1:]:
                    eligible &= equal(f[group[0]],f[i])
            if not eligible:
                continue
            regions = tuple(tuple(f[i] for i in r) for r in regs)
            for r in regions:
                if len(r)>1:
                    for i,j in enumerate(r):
                        eligible &= ~equal(r[i-1],j)
            assert eligible
            tips = tuple(tuple(sorted(owner[f[i]] for i in g)) for g in occ)
            ans.append((eligible,regions,tips))
        return ans

    st,hard = Counter(hard_cores=1),Counter()
    for faces in layouts(N,P):
        for opts in product(*(options(f) for f in faces)):
            eligible = allw
            regions = []
            for t,rs,_ in opts:
                eligible &= t
                regions.extend(rs)
            st["topologies"] += 1
            pending = eligible&bad
            if not pending:
                st["perimeter"] += 1
                continue
            pairs = {tuple(sorted(ab)) for r in regions for ab in combinations(r,2)}
            failures = []
            while pending:
                j = (pending&-pending).bit_length()-1
                w = W[j]
                match = eligible
                for a,b in pairs:
                    match &= eq[a,b] if w[a]==w[b] else ~eq[a,b]
                if not match&~bad:
                    failures.append(w)
                pending &= ~match
            if not failures:
                st["sector_permutations"] += 1
                continue
            for rich in (False,True):
                masks = ((1<<len(failures))-1,)
                for r in regions:
                    if len(r)>3:
                        B = tuple(canon(w[i] for i in r) for w in failures)
                        cap = cover_region(B,rich)
                        masks = minimal(a&b for a in masks for b in cap)
                        if masks==(0,):
                            break
                if masks==(0,):
                    st["multi_hub_cap" if rich else "dissection"] += 1
                    break
            else:
                st["unsettled"] += 1
                tips = tuple(sorted(g for _,_,gs in opts for g in gs))
                hard[tips] += 1
    return st,hard

start = monotonic()
tot,done,hard = Counter(),0,[]
atlas = nx.graph_atlas_g()
for idx,G in enumerate(atlas):
    if len(G)!=7 or not nx.is_connected(G) or not nx.check_planarity(G)[0]:
        continue
    st,rows = analyze(G)
    tot.update(st)
    done += 1
    if rows:
        hard.append((idx,sorted(rows.items())))
        print("RESIDUAL",idx,"EDGES",sorted(G.edges()),"TOPOLOGIES",sum(rows.values()),
              "TIP_GRAPHS",len(rows),flush=True)
    if monotonic()-start>215:
        break
print("ATLAS_END",idx,"DISKS_OR_OTHER_CONNECTED_CORES",done,"TOTAL",dict(tot))
print("RESIDUAL_INPUTS (atlas index, [(external neighbor sets, multiplicity)])",hard)
```
