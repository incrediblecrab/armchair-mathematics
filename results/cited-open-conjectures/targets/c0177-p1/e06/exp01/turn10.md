```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict, deque
from functools import lru_cache
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

# Put additional D pressure directly on the spare ports of two overlapping
# seeds. Every group of two ports receives Petersen-minus-an-edge; every
# group of three receives Petersen-minus-a-vertex. No intervening paths.
P = nx.petersen_graph()
def pole(kind):
    q = P.copy()
    if kind == 2:
        u,v = min(tuple(sorted(e)) for e in q.edges())
        q.remove_edge(u,v); roots = (u,v)
    else:
        roots = tuple(sorted(q[0])); q.remove_node(0)
    ids = sorted(q); idx = {u:i for i,u in enumerate(ids)}
    return [{idx[v] for v in q[u]} for u in ids], tuple(idx[u] for u in roots)
poles = {k:pole(k) for k in (2,3)}

def pairs(g):
    out = []
    for i in range(len(g)):
        ds = {i:0}; Q = deque([i])
        while Q:
            u = Q.popleft()
            if ds[u] == 3: continue
            for v in g[u]:
                if v not in ds: ds[v] = ds[u]+1; Q.append(v)
        out.extend((i,j,d) for j,d in ds.items() if i<j)
    return out

def x(i,c): return 4*i+c+1

def formula(n,ds):
    F = [[x(i,c) for c in range(4)] for i in range(n)]
    for i in range(n):
        F.extend([-x(i,c),-x(i,b)] for c,b in combinations(range(4),2))
    for i,j,d in ds:
        F.extend([-x(i,c),-x(j,c)] for c,h in enumerate((1,1,2,3)) if d<=h)
    return F

for k,(g,R) in poles.items():
    # Calibrate the D requirement and the exact boundary obstruction. A
    # neutral root is low, with no D among its neighbours; such a pole can
    # be joined to low outside ports even if those ports see both C and D.
    ds=pairs(g); F=formula(len(g),ds); masks=[]; neutral=[]
    with Solver(name='g4',bootstrap_with=F) as H:
        for mask in range(1<<k):
            ass=[-x(i,3) for i in range(len(g))]
            ass += [x(u,2) if mask>>j&1 else -x(u,2) for j,u in enumerate(R)]
            if H.solve(assumptions=ass): masks.append(mask)
        for bits in product(range(2),repeat=k):
            ass=[x(u,c) for u,c in zip(R,bits)]
            ass.extend(-x(v,3) for u in R for v in g[u])
            if H.solve(assumptions=ass): neutral.append(''.join('AB'[c] for c in bits))
    if k==2: assert not masks
    print("Petersen pole",k,"ABC-only root-C masks",masks,
          "neutral low root strings",neutral,flush=True)

def supports(n,r):
    group=[tuple((h+s*i)%n for i in range(n)) for s in (-1,1) for h in range(n)]
    for S in combinations(range(n),r):
        images=[tuple(sorted(g[i] for i in S)) for g in group]
        if S==min(images): yield S,[g for g,T in zip(group,images) if T==S]

def overlaps(m,n):
    for r in range(1,m+1):
        for L,LG in supports(m,r):
            for R,RG in supports(n,r):
                if m==n and L>R: continue
                seen=set()
                for p in permutations(R):
                    for ts in product(('X','T'),repeat=r):
                        key=tuple(zip(L,p,ts))
                        if key in seen: continue
                        for f in LG:
                            for g in RG:
                                z=tuple(sorted((f[i],g[j],t) for i,j,t in key))
                                seen.add(z)
                                if m==n and L==R:
                                    seen.add(tuple(sorted((j,i,t) for i,j,t in z)))
                        yield key

def base(m,n,key):
    g=[set() for _ in range(m+n)]
    def edge(i,j):
        assert i!=j and j not in g[i]
        g[i].add(j); g[j].add(i)
    seeds=[set(range(m)),set(range(m,m+n))]
    free=[]; private=[]; used=set()
    for a,h in ((0,m),(m,n)):
        for i in range(h): edge(a+i,a+(i+1)%h)
    for i,j,t in key:
        j+=m; a=len(g); k=4 if t=='X' else 3
        g.extend(set() for _ in range(k))
        for u,v in ([(0,2),(0,3),(1,2),(1,3),(2,3)] if t=='X'
                    else [(0,1),(0,2),(1,2)]):
            edge(a+u,a+v)
        edge(i,a); edge(j,a+1); used.update((i,j))
        for h in (0,1):
            seeds[h].update((a+h,a+2,a+3) if t=='X' else range(a,a+3))
        if t=='T': free.append((a+2,))
    for i in range(m+n):
        if i in used: continue
        a=len(g); g.extend(set() for _ in range(3))
        edge(a,a+1); edge(a,a+2); edge(a+1,a+2); edge(i,a)
        free.append((a+1,a+2)); private.append(a); seeds[int(i>=m)].update(range(a,a+3))
    return g,seeds,free,private

@lru_cache(None)
def parts(xs):
    if not xs: return ((),)
    out=[]
    for k in (2,3):
        for ys in combinations(xs[1:],k-1):
            B=(xs[0],)+ys
            out.extend((B,)+q for q in parts(tuple(x for x in xs if x not in B)))
    return tuple(out)

@lru_cache(None)
def groupings(sizes):
    # Quotient the port partitions by the independent swaps of the two
    # free vertices of each private triangle. Pole root permutations are
    # realized by automorphisms (also verify that fact below).
    labels=tuple(i for i,s in enumerate(sizes) for _ in range(s))
    seen=set(); out=[]
    for q in parts(tuple(range(sum(sizes)))):
        tag=tuple(sorted(tuple(sorted(labels[x] for x in B)) for B in q))
        if tag not in seen: seen.add(tag); out.append(q)
    return tuple(out)

for k,(g,R) in poles.items():
    G=nx.Graph({i:sorted(a) for i,a in enumerate(g)})
    perms={tuple(f[i] for i in R)
           for f in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()}
    assert perms==set(permutations(R))

def close(g,seeds,slots,q):
    h=[set(a) for a in g]; cuts=list(seeds); reps=[]
    for B in q:
        p,R=poles[len(B)]; a=len(h)
        h.extend({a+v for v in b} for b in p)
        for i,r in zip(B,R):
            u=slots[i]; h[u].add(a+r); h[a+r].add(u)
        if len(B)==2: cuts.append(set(range(a,len(h))))
        reps.append(tuple(a+r for r in R))
    assert all(len(b)==3 for b in h)
    return h,cuts,reps

def test(g,cuts,free,private,reps):
    n=len(g); ds=pairs(g); F=formula(n,ds)
    F.extend([x(i,3) for i in S] for S in cuts)
    boundary=[[x(i,0),x(i,1)] for i in free]+[[x(i,2)] for i in private]
    neutral=[]
    for R in reps:
        for u in R:
            neutral.append([x(u,0),x(u,1)])
            neutral.extend([-x(v,3)] for v in g[u] if v not in free)
    for stage,K in ((1,boundary+neutral),(2,boundary)):
        with Solver(name='g4',bootstrap_with=F+K) as H:
            if not H.solve(): continue
            M=set(H.get_model())
        s=[next(c for c in range(4) if x(i,c) in M) for i in range(n)]
        assert all(s[i]!=s[j] or d>(1,1,2,3)[s[i]] for i,j,d in ds)
        return stage,''.join('ABCD'[c] for c in s),0

    # Unrestricted extension: learn D-hitting clauses only from A,B,C
    # infeasibility in the original host metric, and verify all seed clauses.
    on=lambda i:3*n+i+1
    v=lambda i,c:3*i+c+1
    abc=[[-on(i),v(i,0),v(i,1),v(i,2)] for i in range(n)]
    for i,j,d in ds:
        abc.extend([-v(i,c),-v(j,c)] for c,h in enumerate((1,1,2)) if d<=h)
    learned=[sorted(S) for S in cuts]
    with Solver(name='g4',bootstrap_with=abc) as A, Solver(name='g4',bootstrap_with=[
        [-i-1,-j-1] for i,j,d in ds]) as H:
        for S in learned:
            assert not A.solve(assumptions=[on(i) for i in S])
            H.add_clause([i+1 for i in S])
        while H.solve():
            D={i-1 for i in H.get_model() if 1<=i<=n}
            if A.solve(assumptions=[on(i) for i in range(n) if i not in D]):
                M=set(A.get_model())
                s=[3 if i in D else next(c for c in range(3) if v(i,c) in M) for i in range(n)]
                assert all(s[i]!=s[j] or d>(1,1,2,3)[s[i]] for i,j,d in ds)
                return 3,''.join('ABCD'[c] for c in s),len(learned)-len(cuts)
            S=sorted(a-on(0) for a in A.get_core()); learned.append(S)
            H.add_clause([i+1 for i in S])
        assert all(not A.solve(assumptions=[on(i) for i in S]) for S in learned)
    print("COUNTEREXAMPLE edges",[(i,j) for i,b in enumerate(g) for j in sorted(b) if i<j],
          "ABC-uncolourable sets",learned,flush=True)
    raise SystemExit

start=monotonic()
for m,n in ((3,3),(3,5),(5,5),(3,7),(5,7)):
    hist=Counter(); bypole=defaultdict(Counter); hardest=None; complete=True
    for key in overlaps(m,n):
        g,seeds,free,private=base(m,n,key)
        slots=tuple(x for B in free for x in B)
        if not 2<=len(slots)<=9: continue
        for q in groupings(tuple(map(len,free))):
            h,cuts,reps=close(g,seeds,slots,q)
            stage,w,c=test(h,cuts,slots,private,reps)
            hist[stage]+=1; bypole[tuple(sorted(map(len,q)))][stage]+=1
            if hardest is None or (stage,c)>hardest[0]:
                hardest=((stage,c),key,tuple(tuple(slots[i] for i in B) for B in q),w)
        if monotonic()-start>260: complete=False; break
    print("rows",m,n,"2..9 spare ports","complete",complete,"stages",sorted(hist.items()),
          "by pole arities",[(a,sorted(v.items())) for a,v in sorted(bypole.items())],
          "hardest (stage/cuts,overlap,pole groups,witness)",hardest,flush=True)
    if not complete: break
```
