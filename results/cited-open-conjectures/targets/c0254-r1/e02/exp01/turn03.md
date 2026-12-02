```python
import itertools as it
import shutil
import subprocess
from collections import Counter, defaultdict
from functools import lru_cache

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def edges(g):
    return [(v,u) for v,row in enumerate(g) for u in bits(row) if v < u]

def adj(n, es):
    g = [0]*n
    for v,u in es:
        assert v != u and not (g[v] >> u & 1)
        g[v] |= 1 << u
        g[u] |= 1 << v
    return tuple(g)

def port(g):
    p, = (v for v,row in enumerate(g) if row.bit_count() == 2)
    return p

def connected(g):
    seen = todo = 1
    while todo:
        b = todo & -todo
        todo ^= b
        add = g[b.bit_length()-1] & ~seen
        todo |= add
        seen |= add
    return seen.bit_count() == len(g)

def canon(g):
    n = len(g)
    P = tuple(sum(1 << v for v,row in enumerate(g) if row.bit_count()==d)
              for d in sorted({row.bit_count() for row in g}))
    def visit(P):
        while True:
            Q = []
            for cell in P:
                if cell & (cell-1) == 0:
                    Q.append(cell)
                else:
                    groups = {}
                    for v in bits(cell):
                        k = tuple((g[v]&c).bit_count() for c in P)
                        groups[k] = groups.get(k,0) | 1 << v
                    Q.extend(groups[k] for k in sorted(groups))
            if len(P)==len(Q):
                break
            P = tuple(Q)
        if len(P)==n:
            order = [c.bit_length()-1 for c in P]
            label = {v:1 << i for i,v in enumerate(order)}
            return tuple(sum(label[u] for u in bits(g[v])) for v in order)
        i = min((i for i,c in enumerate(P) if c & (c-1)),key=lambda i:P[i].bit_count())
        c = P[i]
        return min(visit(P[:i]+(1 << v,c ^ (1 << v))+P[i+1:]) for v in bits(c))
    return visit(P)

def cubic_catalogue():
    geng = shutil.which("geng") or shutil.which("nauty-geng")
    if geng:
        import networkx as nx
        return {n:[adj(n,nx.from_graph6_bytes(s).edges()) for s in
                   subprocess.check_output([geng,"-cq","-d3","-D3",str(n)]).splitlines()]
                for n in range(4,13,2)}
    C = {4:[adj(4,it.combinations(range(4),2))]}
    A = {}
    for n in (5,7,9,11):
        gs = set()
        for g in C[n-1]:
            es = edges(g)
            for e in es:
                a,b = e
                gs.add(canon(adj(n,[f for f in es if f!=e]+[(a,n-1),(b,n-1)])))
        for g in A.get(n-2,()):
            p = port(g)
            a,b = bits(g[p])
            u,v = n-2,n-1
            gs.add(canon(adj(n,[e for e in edges(g) if p not in e]+
                             [(p,u),(p,v),(u,v),(u,a),(v,b)])))
        for g in A.get(n-4,()):
            r,u,v,t = range(n-4,n)
            gs.add(canon(adj(n,edges(g)+[(port(g),t),(t,u),(t,v),(u,v),(u,r),(v,r)])))
        A[n] = gs
        C[n+1] = set()
        for g in gs:
            p,es = port(g),edges(g)
            for e in es:
                if p not in e:
                    a,b = e
                    C[n+1].add(canon(adj(n+1,[f for f in es if f!=e]+[(a,n),(b,n),(p,n)])))
    return C

C = cubic_catalogue()
assert [len(C[n]) for n in sorted(C)] == [1,2,5,19,85]

@lru_cache(None)
def planes(n):
    full = (1 << (1 << n))-1
    return full,tuple((full//((1 << (1 << v))+1)) << (1 << v) for v in range(n))

def valid_masks(g):
    ok,M = planes(len(g))
    for v,row in enumerate(g):
        for a,b in it.combinations(bits(row),2):
            ok &= (M[v]|M[a]|M[b]) & ~(M[v]&M[a]&M[b])
    return bits(ok)

def local_profile(g):
    p = port(g)
    out = [set(),set()]
    for m in valid_masks(g):
        c = m >> p & 1
        if not c or not (g[p]&m):
            out[c].add(2*m.bit_count()-len(g))
    return tuple(map(frozenset,out))

# The two size-aware frontier witnesses from turn 1; no cross-run files.
seed_graphs = [
    adj(5,[(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4)]),
    adj(7,[(0,5),(0,6),(1,3),(1,4),(1,6),(2,3),(2,4),(2,6),(3,5),(4,5)])
]
seeds = {len(g):(local_profile(g),g) for g in seed_graphs}
assert [seeds[n][0] for n in (5,7)] == [({-1},{1}),({-1},set())]

# A kernel entry (c,i,j,w) records root color, two child modes, block weight.
# Child modes 0,1 use O,S as given; 2,3 use their sign reversals.
def mode(c,same):
    return 2*(1-c)+same

@lru_cache(None)
def kernel(desc):
    T = set()
    for w,(c,free),(a,afree),(b,bfree) in desc:
        if c and not free:
            continue
        for i,j in it.product(range(1+afree),range(1+bfree)):
            T.add((c,mode(a,i),mode(b,j),w))
    return tuple(sorted(T))

single = tuple(sorted((c,mode(c,i),mode(c,j),2*c-1)
                      for c,i,j in it.product(range(2),repeat=3) if c+i+j<=1))
rules = defaultdict(dict)
rules[1][single] = ((0,),0,0,0)
for n in sorted(C):
    kept = skipped = 0
    for g in C[n]:
        for v in range(n):
            lo = (1 << v)-1
            h = tuple((row&lo) | ((row>>(v+1))<<v) for u,row in enumerate(g) if u!=v)
            if not connected(h):
                skipped += 1
                continue
            kept += 1
            terms = tuple(u for u,row in enumerate(h) if row.bit_count()==2)
            assert len(terms)==3
            desc = set()
            for m in valid_masks(h):
                states = tuple((m>>u&1, not (h[u] & (m if m>>u&1 else ~m))) for u in terms)
                desc.add((2*m.bit_count()-len(h),*states))
            for i,j,k in it.permutations(range(3)):
                T = kernel(tuple(sorted((w,s[i],s[j],s[k]) for w,*s in desc)))
                rules[n-1].setdefault(T,(h,terms[i],terms[j],terms[k]))
    print("cubic order, graphs, connected/disconnected deletions, distinct ordered kernels:",
          n,len(C[n]),kept,skipped,len(rules[n-1]),flush=True)

@lru_cache(None)
def signed(P):
    return (*P,*(frozenset(-x for x in A) for A in P))

@lru_cache(None)
def plus(A,B):
    return frozenset(a+b for a in A for b in B)

def combine(T,P,Q):
    L,R = signed(P),signed(Q)
    out = [set(),set()]
    for c,i,j,w in T:
        out[c].update(w+t for t in plus(L[i],R[j]))
    return tuple(map(frozenset,out))

def sub(P,Q):
    return P[0]<=Q[0] and P[1]<=Q[1]

def show(P):
    return tuple(tuple(sorted(A)) for A in P)

def attach(template,g,h):
    block,r,a,b = template
    x,y = len(block),len(block)+len(g)
    out = list(block)+[row<<x for row in g]+[row<<y for row in h]
    for v,u in [(a,x+port(g)),(b,y+port(h))]:
        out[v] |= 1<<u
        out[u] |= 1<<v
    assert port(out)==r and connected(out)
    return tuple(out)

F = {}
by_n = defaultdict(list)
tested = 0
closed = False
for n in range(5,122,2):
    candidates = {}
    if n in seeds:
        P,g = seeds[n]
        candidates[P] = ("seed",g)
    for d,templates in rules.items():
        for l in tuple(by_n):
            r = n-d-l
            if r not in by_n:
                continue
            for P,Q in it.product(by_n[l],by_n[r]):
                for T,template in templates.items():
                    R = combine(T,P,Q)
                    candidates.setdefault(R,("join",template,P,Q))
                    tested += 1
    keep = [P for P in candidates if not any(sub(Q,P) for Q in F)
            and not any(Q!=P and sub(Q,P) for Q in candidates)]
    for P in sorted(keep,key=show):
        r = candidates[P]
        F[P] = r[1] if r[0]=="seed" else attach(r[1],F[r[2]],F[r[3]])
        assert len(F[P])==n
        by_n[n].append(P)
        print("frontier index, order, (O,S):",len(F)-1,n,show(P),flush=True)
    if n >= max(13,2*max(by_n)+max(rules)):
        closed = True
        break
print("processed through order, kernel/pair evaluations, closed:",n,tested,closed)

def hub_support(tri):
    out = set()
    for choice in (-1,0,1,2):
        A,B,C = (P[int(i==choice)] for i,P in enumerate(tri))
        out.update(1+t+z for t in plus(A,B) for z in C)
    return out

def hub_graph(tri):
    g = [0]
    for P in tri:
        h = F[P]
        x = len(g)
        g.extend(row<<x for row in h)
        p = x+port(h)
        g[0] |= 1<<p
        g[p] |= 1
    assert connected(g) and all(row.bit_count()==3 for row in g)
    assert all(not(row>>v&1) and all(g[u]>>v&1 for u in bits(row)) for v,row in enumerate(g))
    return tuple(g)

stats = Counter()
for tri in it.combinations_with_replacement(F,3):
    vals = hub_support(tri)
    hit = tuple(sorted(vals & {-2,0,2}))
    stats[hit] += 1
    if len(F)<=8:
        print("triple, exact D with black hub:",tuple(list(F).index(P) for P in tri),sorted(vals))
    if not hit:
        from pysat.solvers import Solver
        from pysat.card import CardEnc
        g = hub_graph(tri)
        n = len(g)
        clauses = []
        for v,row in enumerate(g):
            for a,b in it.combinations(bits(row),2):
                cl = [v+1,a+1,b+1]
                clauses.extend([cl,[-t for t in cl]])
        lits = list(range(1,n+1))
        lo = CardEnc.atleast(lits,bound=n//2-1,top_id=n)
        hi = CardEnc.atmost(lits,bound=n//2+1,top_id=lo.nv)
        with Solver(bootstrap_with=clauses+lo.clauses+hi.clauses) as solver:
            sat = solver.solve()
        print("SURVIVOR: order, edges, direct SAT:",n,edges(g),sat)
        assert not sat
        break
print("target intersections at black hub and counts:",dict(stats))
if closed:
    U = [P for P in F if not any(Q!=P and sub(Q,P) for Q in F)]
    print("size-independent minimal profile indices:",[list(F).index(P) for P in U])
    for d,templates in sorted(rules.items()):
        counts = Counter()
        for P,Q,T in it.product(U,U,templates):
            R = combine(T,P,Q)
            dom = tuple(list(F).index(V) for V in U if sub(V,R))
            assert dom
            counts[dom] += 1
        print("block order, dominating minimal indices -> kernel/pair count:",d,dict(counts))
```
