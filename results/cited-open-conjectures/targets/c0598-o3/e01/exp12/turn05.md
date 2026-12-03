```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, deque
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def pack(B,C,w):
    # Reversed, equal-second, one-cross, disjoint, in that order.
    return B | (C<<w) | ((B|C)<<(2*w)) | (C<<(3*w))

# For a row a and one external vertex (j,c,e), the possible edge masks
# as b varies are {R,X} if a=e, and {S,X,J} otherwise. All alternatives
# exist at m=4. With a nonempty union and <=1 mandatory adjacent layer,
# take k-1 consecutive row layers plus the external vertex: choose the
# unique mandatory layer as endpoint (any possible layer if none);
# choose nonneighbors on every other layer. This induces P_k.
# If a group's union is empty, X is empty and the other group's nonempty
# union has empty intersection. Thus both intersections have >=2 oriented
# offsets in any P_k-free case. Each contains one of the pairs below.

@lru_cache(None)
def layer_data(k):
    F = (1<<k)-1
    holes = [sum(1<<j for j in o) for o in combinations(range(k),3)]
    def shift(s,d):
        d %= k
        return ((s<<d)|(s>>(k-d))) & F
    pairs = [1<<d for d in range(1,(k-1)//2+1)]
    if not k%2:
        pairs.append(1|(1<<(k//2)))
    def missed(o,p):
        s = F
        for d in range(k):
            if p >> min(d,k-d) & 1:
                s &= shift(o,d)
        return s
    misses = {p:[missed(o,p) for o in holes] for p in set(pairs+[2])}
    @lru_cache(None)
    def legal(i,j):
        # Perfect matching of occupied layers using only passes and cycle edges.
        dest = F ^ holes[j]
        matched = {}
        def augment(u,seen):
            for v in (u,(u-1)%k,(u+1)%k):
                if not dest>>v & 1 or v in seen:
                    continue
                seen.add(v)
                if v not in matched or augment(matched[v],seen):
                    matched[v] = u
                    return True
            return False
        return all(augment(u,set()) for u in bits(F ^ holes[i]))
    return holes,pairs,misses,shift,legal

def layer_schedule(k,B,C):
    holes,pairs,miss,shift,legal = layer_data(k)
    # All cross-row vertices are covered in each of these layouts, in
    # every supergraph of the template having the specified row edges.
    good = [i for i in range(len(holes)) if not (miss[B][i]|miss[C][i])]
    for i in good:
        if not miss[2][i]:
            return (holes[i],)
    q = deque()
    seen = set()
    for i in good:
        if holes[i]&1:  # rotate the initial omitted triple to include 0
            s = miss[2][i]
            q.append((i,s,(holes[i],)))
            seen.add((i,s))
    while q:
        i,s,hist = q.popleft()
        reach = s|shift(s,1)|shift(s,-1)
        for j in good:
            t = reach & miss[2][j]
            if (j,t) in seen or not legal(i,j):
                continue
            if not t:
                return hist+(holes[j],)
            seen.add((j,t))
            q.append((j,t,hist+(holes[j],)))

@lru_cache(None)
def world(k,m):
    V = [(i,a,b) for a in range(m) for i in range(k) for b in range(m) if a!=b]
    w = k//2+1
    n = len(V)
    T = [[0]*n for _ in range(4*w)]
    base = [0]*n
    def feat(u,v):
        i,a,b = V[u]
        j,c,e = V[v]
        d = min((i-j)%k,(j-i)%k)
        if a==c:
            return -1
        t = 0 if a==e and b==c else 1 if b==e else 2 if a==e or b==c else 3
        return t*w+d
    for u,(i,a,b) in enumerate(V):
        for v,(j,c,e) in enumerate(V):
            if a==c:
                if (i-j)%k in (1,k-1):
                    base[u] |= 1<<v
            else:
                T[feat(u,v)][u] |= 1<<v
    def graph(h):
        A = base[:]
        for f in bits(h):
            A = [x|y for x,y in zip(A,T[f])]
        return A
    return V,graph,feat

def domination(k,m,h,budget):
    V,graph,_ = world(k,m)
    A = graph(h)
    F = [v for v,(_,a,b) in enumerate(V) if max(a,b)<4]
    adj = [A[v]|(1<<v) for v in F]
    clauses = sorted({tuple(j+1 for j,c in enumerate(adj) if c>>r & 1)
                      for r in range(len(V)) if not adj[0]>>r & 1},key=len)
    enc = CardEnc.atmost(lits=list(range(2,len(F)+1)),bound=k-4,
                         top_id=len(F),encoding=EncType.seqcounter)
    with Solver(name='g4',bootstrap_with=enc.clauses) as sat:
        for cl in clauses:
            sat.add_clause(list(cl))
        sat.conf_budget(budget)
        if sat.solve_limited() is not True:
            return None
        pos = set(sat.get_model())
    D = [F[0]]+[F[j] for j in range(1,len(F)) if j+1 in pos]
    def covers(h):
        A = graph(h)
        c = 0
        for u in D:
            c |= A[u]|(1<<u)
        return c.bit_count()==len(V)
    assert len(D)<=k-3 and covers(h)
    core = h
    for f in bits(h):
        if covers(core^(1<<f)):
            core ^= 1<<f
    # At m=6 this covers every m>=4: a test vertex uses at most two
    # labels other than the four labels reserved for these cops.
    return core,tuple(V[v] for v in D)

def path_cube(k,m,h):
    V,graph,feat = world(k,m)
    A = graph(h)
    U = (1<<len(V))-1
    L = [max(a,b)+1 for i,a,b in V]
    R = [sum(1<<u for u,(_,a,b) in enumerate(V) if a<=s and b<=s+(a==s))
         for s in range(m+1)]
    @lru_cache(32768)
    def extend(n,P,T,s):
        if not P or T.bit_count()<n-1:
            return None
        if n==1:
            return (next(bits(P)),)
        for v in bits(P&R[s]):
            z = extend(n-1,T&A[v],T&~A[v],max(s,L[v]))
            if z:
                return (v,)+z
    z = extend(k-1,A[0],U & ~(A[0]|1),2)
    extend.cache_clear()
    if not z:
        return None
    p = (0,)+z
    req = forbid = 0
    assert len(set(p))==k
    for i,j in combinations(range(k),2):
        u,v = p[i],p[j]
        edge = j==i+1
        assert bool(A[u]>>v&1)==edge
        f = feat(u,v)
        if f>=0:
            if edge:
                req |= 1<<f
            else:
                forbid |= 1<<f
    return req,forbid,tuple(V[u] for u in p)

left = {}
for k in range(8,15):
    w = k//2+1
    _,pairs,_,_,_ = layer_data(k)
    unresolved = []
    solved = []
    stats = Counter()
    examples = {}
    for B in pairs:
        for C in pairs:
            h = pack(B,C,w)
            a = layer_schedule(k,B,C)
            if a:
                typ = "row layouts "+str(len(a))
                ex = tuple(tuple(bits(o)) for o in a)
                core = h
            else:
                D = domination(k,6,h,2000)
                if D is None:
                    unresolved.append(h)
                    continue
                core,ex = D
                typ = "mixed dominating"
            solved.append(core)
            stats[typ] += 1
            examples.setdefault(typ,((B,C),ex))
    print("k",k,"necessary minimal pairs",len(pairs)**2,"certified",dict(stats),
          "still open",len(unresolved),"examples",examples,flush=True)
    if unresolved:
        left[k] = (solved,unresolved)

# For k>=15 each of the 3 offset pairs (same row plus the two cross
# groups) forbids just one unoriented difference between omitted layers.
# Max degree <=6, so greedy chooses 3 independent holes (15>2*7).
# Compare this arithmetic with direct pair checking at the first two k.
for k in (15,16):
    _,pairs,_,_,_ = layer_data(k)
    assert all(len(layer_schedule(k,B,C))==1 for B in pairs for C in pairs)
print("large-k check: all pair templates directly dominated at k=15,16",flush=True)

for k,(solved,unresolved) in sorted(left.items()):
    w = k//2+1
    stats = Counter()
    unknown = []
    examples = {}
    finished = 0
    # Each forbidden cube below has a checked certificate valid on its
    # entire subcube. Only templates not already disposed of need a query.
    with Solver(name="g4") as sat:
        def block(req,forbid=0):
            assert not req&forbid
            sat.add_clause([-(v+1) for v in bits(req)]+[v+1 for v in bits(forbid)])
        for core in solved:
            block(core)
        for h0 in unresolved:
            if monotonic()-start>245:
                break
            assumptions = [f+1 for f in bits(h0)]
            while monotonic()-start<245 and sat.solve(assumptions=assumptions):
                model = set(sat.get_model())
                h = sum(1<<j for j in range(4*w) if j+1 in model)
                p = path_cube(k,4,h)
                if p:
                    req,forbid,ex = p
                    typ = "P at 4"
                else:
                    D = domination(k,6,h,12000)
                    if D:
                        (req,ex),forbid,typ = D,0,"universal dominating"
                    else:
                        p = path_cube(k,5,h)
                        D = domination(k,4,h,12000) if p else None
                        if p and D:
                            req,forbid,ex = p
                            req |= D[0]
                            typ = "dominating at 4; P from 5"
                        else:
                            unknown.append(h)
                            req,forbid,ex,typ = h,((1<<(4*w))-1)^h,None,"unresolved mask"
                assert not(req&~h or forbid&h)
                block(req,forbid)
                stats[typ] += 1
                examples.setdefault(typ,(hex(h),ex))
                if len(unknown)>=30:
                    break
            if monotonic()-start>=245 or len(unknown)>=30:
                break
            finished += 1
    print("residual k",k,"exhausted templates",finished,"of",len(unresolved),
          "cube counts",dict(stats),"unresolved examples",list(map(hex,unknown[:10])),
          "cert examples",examples,flush=True)
print("seconds",round(monotonic()-start,2))
```
