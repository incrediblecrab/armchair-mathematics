```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from time import monotonic

# Refine the three explicit failures of the selected-tip test from turn 11.
# A side of a private edge in a bounded nontriangular face of the partial
# embedding must acquire a third corner. Enumerate *all* choices for that
# corner, not just completions induced on the currently displayed vertices.
cases = {
    "path": ([(0,1),(0,4),(1,2),(2,3)],
             [(0,),(0,),(0,),(1,2),(2,1)]),
    "triangle_leaves": ([(0,1),(0,2),(0,4),(1,2),(2,3)],
                        [(),(0,),(),(1,2),(2,1)]),
    "bowtie": ([(0,1),(0,4),(1,4),(2,3),(2,4),(3,4)],
               [(0,),(0,),(0,),(0,),()])
}

def cyc(w):
    w = tuple(w)
    return min(w[i:]+w[:i] for i in range(len(w)))

def edge(x,y):
    return min(x,y),max(x,y)

def edges(F):
    return frozenset(edge(w[i-1],v) for w in F for i,v in enumerate(w))

def embeddings(E):
    n = max(max(e) for e in E)+1
    N = [sorted(v for v in range(n) if edge(u,v) in E) for u in range(n)]
    choices = [[(ns[0],)+t for t in permutations(ns[1:])] for ns in N]
    done = set()
    for R in product(*choices):
        darts = {(v,w) for v,ns in enumerate(N) for w in ns}
        F = []
        while darts:
            u,v = next(iter(darts))
            f = []
            while (u,v) in darts:
                darts.remove((u,v))
                f.append(u)
                ns = R[v]
                u,v = v,ns[(ns.index(u)+1)%len(ns)]
            F.append(cyc(f))
        if n-len(E)+len(F)!=2:
            continue
        for i,r in enumerate(F):
            if min(r)>=5:
                continue
            inside = tuple(sorted(F[:i]+F[i+1:]))
            key = min((r,inside),(cyc(r[::-1]),tuple(sorted(cyc(f[::-1]) for f in inside))))
            if key not in done:
                done.add(key)
                yield key

COL = tuple(product(range(4),repeat=5))
@lru_cache(None)
def ok_private(neighbors,ext_seen):
    result = 0
    for j,c in enumerate(COL):
        seen = ext_seen
        for v in neighbors:
            seen |= 1<<c[v]
        if seen.bit_count()>=3:
            result |= 1<<j
    return result

@lru_cache(None)
def words(k):
    if k==0:
        return ((),)
    return tuple(w+(c,) for w in words(k-1) for c in range(min(4,max(w,default=-1)+2)))

@lru_cache(None)
def sufficient(E):
    n = max(max(e) for e in E)+1
    R = range(5,n)
    N = [[u for u in range(n) if edge(v,u) in E] for v in range(5)]
    assert all(len(ns)>=3 for ns in N)
    assert all(any(v in ns for ns in N) for v in R)
    inside = [tuple(u for u in ns if u<5) for ns in N]
    outside = [tuple(u-5 for u in ns if u>=5) for ns in N]
    PE = [(u-5,v-5) for u,v in E if u>=5]
    # If all failing words have one fixed equality, join that pair through
    # connected U, delete U, and four-color. Alternatively a contraction
    # of U ensures at most three public colors, without additional edges.
    equalities = set(combinations(range(n-5),2))
    anybad = bad3 = False
    for w in words(n-5):
        if any(w[i]==w[j] for i,j in PE):
            continue
        accepted = (1<<len(COL))-1
        for ns,ps in zip(inside,outside):
            mask = 0
            for i in ps:
                mask |= 1<<w[i]
            accepted &= ok_private(ns,mask)
            if not accepted:
                break
        if not accepted:
            anybad = True
            bad3 |= max(w)<3
            equalities = {(i,j) for i,j in equalities if w[i]==w[j]}
            if bad3 and not equalities:
                return None
    return "all" if not anybad else "hub" if not bad3 else "one_edge"

def extensions(face,ii,E,n):
    f = face[ii:]+face[:ii]
    u,v = f[:2]
    # Existing w must be accessible in this face and the triangle cannot
    # straddle a displayed edge. In particular a chord already elsewhere
    # in the embedding cannot be duplicated.
    for j in range(2,len(f)):
        w = f[j]
        if w in (u,v):
            continue
        new = []
        allowed = True
        for arc in (f[1:j+1],f[j:]+(u,)):
            if len(arc)==2:
                continue
            a,b = arc[0],arc[-1]
            if edge(a,b) in E or max(a,b)<5:
                allowed = False
                break
            new.append(cyc(arc))
        if allowed:
            yield (cyc((u,v,w)),*new)
    # All private vertices are displayed, so a previously unseen corner
    # is public. It is an actual neighbor of U, as required by the hub.
    yield (cyc((u,v,n)),cyc((u,n)+f[1:]))

def refine(r,F,depth,stats,cache):
    key = (r,F,depth)
    if key in cache:
        return cache[key]
    E = edges((r,)+F)
    cert = sufficient(E)
    if cert:
        stats[cert] += 1
        cache[key] = True
        return True
    if depth==0:
        stats["depth_limit"] += 1
        return False
    n = max(max(e) for e in E)+1
    opts = []
    for i,f in enumerate(F):
        if len(f)<=3:
            continue
        for j,u in enumerate(f):
            v = f[(j+1)%len(f)]
            if min(u,v)>=5:
                continue
            ch = tuple(sorted(set(tuple(sorted(F[:i]+F[i+1:]+new))
                         for new in extensions(f,j,E,n))))
            opts.append((int(max(u,v)>=5),len(ch),i,j,ch))
    if not opts:
        stats["no_bounded_nonstriangle"] += 1
        return False
    # Any one complete split suffices. Trying a different edge after an
    # unsuccessful split cannot turn a failed certificate into a rejection.
    for _,_,_,_,children in sorted(opts):
        if all(refine(r,C,depth-1,stats,cache) for C in children):
            stats["forced_triangle_split"] += 1
            cache[key] = True
            return True
    cache[key] = False
    return False

start = monotonic()
for name,(H,T) in cases.items():
    E = frozenset(edge(*e) for e in H)|frozenset(
        (v,5+t) for v,ts in enumerate(T) for t in ts)
    base = list(embeddings(E))
    pending = base.copy()
    print("CASE",name,"embeddings_with_outer_face",len(base),flush=True)
    for depth in range(5):
        s,cache = Counter(),{}
        pending = [(r,F) for r,F in pending if not refine(r,F,depth,s,cache)]
        print("DEPTH",depth,"certified_cumulative",len(base)-len(pending),
              "remaining",len(pending),"search",dict(s),flush=True)
        if not pending or monotonic()-start>175:
            break
    if pending:
        r,F = pending[0]
        print("FIRST_UNRESOLVED_PARTIAL_EMBEDDING",name,"outer_walk",r,
              "bounded_walks",F,"edges",sorted(E),flush=True)
    if monotonic()-start>175:
        break
print("PRIVATE_TABLES",ok_private.cache_info(),"GRAPH_TESTS",sufficient.cache_info())
```
