```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22

# Resolve the four seven-vertex component shapes left by the last test.
# Work on the actual filled graph, without pinning either rim word.
shapes = [
    ((0,1),(0,4),(1,4),(2,3),(2,5),(3,5),(3,6),(4,6)),
    ((0,1),(0,2),(1,2),(2,3),(2,6),(3,4),(3,5),(3,6),(4,5)),
    ((0,1),(0,5),(0,6),(1,2),(2,3),(3,4),(3,6),(4,5)),
    ((0,2),(0,5),(1,2),(1,4),(2,3),(2,5),(3,6),(4,5),(5,6)),
]

def vs(m):
    return tuple(i for i in range(7) if m>>i&1)

@lru_cache(None)
def links(A,v):
    ans = {}
    path = False
    def add(mask,k):
        ans[mask] = min(k,ans.get(mask,100))
    for p in permutations(vs(A[v])):
        bad = [(a,b) for a,b in zip(p,p[1:]) if not A[a]>>b&1]
        if bad:
            add(sum(1<<w for w in set(x for pair in bad for x in pair)),len(bad))
        else:
            path = True
            add(1<<p[0],1)
            add(1<<p[-1],1)
            for a,b in zip(p,p[1:]):
                add((1<<a)|(1<<b),1)
    return path,tuple(ans.items())

@lru_cache(None)
def allowed_links(A,v,e,positive):
    if not e:
        return (0,) if links(A,v)[0] else ()
    masks = [m for m,k in links(A,v)[1] if (e==3 or k<=e) and m&positive==m]
    return tuple(m for m in masks if not any(j!=m and j&m==j for j in masks))

@lru_cache(None)
def choices(A):
    D = []
    for S in sorted(range(128),key=int.bit_count,reverse=True):
        row = []
        for v,N in enumerate(A):
            h,r = N&S,N&~S
            q = int(bool(r))
            for w in vs(r):
                z = r&A[w]
                if z:
                    q = 2
                    if any(A[u]&z for u in vs(z)):
                        q = 3
                        break
            row.append((bool(S>>v&1),h,h.bit_count(),r.bit_count(),q))
        D.append(row)
    return D

@lru_cache(None)
def opts(s,h,b,t):
    idx = np.arange(4**s,dtype=np.uint32)
    seen = np.zeros(len(idx),dtype=np.uint8)
    for i in vs(h):
        seen |= (1<<((idx>>(2*i))&3)).astype(np.uint8)
    pc = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
    return tuple(int.from_bytes(np.packbits(pc[seen|p]>=t,bitorder="little").tobytes(),"little")
                 for p in range(16) if p.bit_count()==b)

@lru_cache(None)
def easy(rows):
    if not rows:
        return True
    used = repeat = 0
    for h,b,t in rows:
        repeat |= h&used
        used |= h
    if used!=repeat:
        sub = [(h&repeat,b,t-(h&~repeat).bit_count()) for h,b,t in rows]
        return easy(tuple(sorted((h,b,t) for h,b,t in sub if b<t)))
    if any(h.bit_count()+b<t for h,b,t in rows):
        return False
    V = vs(used)
    domains = [opts(len(V),sum(1<<i for i,v in enumerate(V) if h>>v&1),b,t)
               for h,b,t in rows]
    domains.sort(key=lambda d:(min(x.bit_count() for x in d),-len(d)))
    states = {domains[0][0]}
    for d in domains[1:]:
        states = {x&y for x in states for y in d}
        if 0 in states:
            return False
    return 0 not in states

def coarse(A,e,t):
    for D in choices(A):
        rows = []
        for (late,h,d,r,clique),k,need in zip(D,e,t):
            kept = k+r
            b = min(3,kept) if late else max(clique,int(kept>0),2*int(kept>d+1))
            if b<need:
                if b+d<need:
                    break
                rows.append((h,b,need))
        else:
            if easy(tuple(sorted(rows))):
                return True
    return False

def boundary_impossible(A,e):
    # For exact exterior degrees 0,1,2, enumerate possible linear/cyclic
    # links. If a cycle is impossible, the two ends of the linear link are
    # the actual outer-boundary neighbors. Forced outer vertices are cofacial.
    forced = set()
    forced_edges = set()
    for v in range(7):
        if e[v]==3:
            continue
        def ok(a,b):
            if a>=7 and b>=7:
                return True
            if max(a,b)>=7:
                return bool(e[min(a,b)])
            return bool(A[a]>>b&1)
        L = vs(A[v])+tuple(range(7,7+e[v]))
        ends = []
        for p in permutations(L):
            if all(ok(a,b) for a,b in zip(p,p[1:])):
                if len(p)>=3 and ok(p[-1],p[0]):
                    break
                ends.append({p[0],p[-1]})
        else:
            if not ends:
                return "no_link"
            forced.add(v)
            for w in set.intersection(*ends):
                if w<7:
                    forced.add(w)
                    forced_edges.add(tuple(sorted((v,w))))
    if any(sum(v in edge for edge in forced_edges)>2 for v in forced):
        return "three_outer_edges"
    G = nx.Graph()
    G.add_nodes_from(range(8))
    G.add_edges_from((v,w) for v in range(7) for w in vs(A[v]))
    G.add_edges_from((7,v) for v in forced)
    if not nx.check_planarity(G)[0]:
        return "not_cofacial"
    return None

def exact_local(A,e,t,S,exterior_first):
    # SAT looks for a precoloring that defeats ALL 4^|S| late assignments.
    # An UNSAT answer thus certifies extension for every possible exterior,
    # including both guarded holes. Its inputs describe a superset of the
    # proper four-colorings of the planar auxiliary graph.
    C = []
    top = 56
    def fresh():
        nonlocal top
        top += 1
        return top
    def ext(v,c):
        return 1+4*v+c
    def col(v,c):
        return 29+4*v+c
    def atleast(xs,k,cond=()):
        for group in combinations(xs,len(xs)-k+1):
            C.append([*cond,*group])
    pos = sum(1<<v for v in range(7) if e[v])
    kept = 127^S
    for v in range(7):
        X = [ext(v,c) for c in range(4)]
        if e[v]<3:
            C.extend([-x for x in group] for group in combinations(X,e[v]+1))
        atleast(X,max(int(e[v]>0),2*int(e[v]>A[v].bit_count()+1)))
        if kept>>v&1:
            K = [col(v,c) for c in range(4)]
            C.append(K)
            C.extend([-a,-b] for a,b in combinations(K,2))
            C.extend([-a,-b] for a,b in zip(X,K))
            for w in vs(A[v]&kept):
                if w<v:
                    C.extend([-col(v,c),-col(w,c)] for c in range(4))
        else:
            # At a deleted star choose at most three retained neighbors to
            # form a clique. They comprise j exterior and len(B) kept vertices.
            ns = vs(A[v]&kept)
            if exterior_first:
                j = min(3,e[v])
                B = ns[:3-j]
            else:
                B = ns[:3]
                j = min(e[v],3-len(B))
            for w,z in combinations(B,2):
                C.extend([-col(w,c),-col(z,c)] for c in range(4))
            if j:
                for cs in permutations(range(4),len(B)):
                    cond = [-col(w,c) for w,c in zip(B,cs)]
                    atleast([X[c] for c in range(4) if c not in cs],j,cond)
    if kept:
        C.append([col(vs(kept)[0],0)])
    # If two vertices have a common exterior neighbor, their exterior color
    # sets intersect. A spanning link path forces at least one contact pattern.
    contacts = {}
    def contact(v,w):
        k = tuple(sorted((v,w)))
        if k not in contacts:
            z = fresh()
            terms = []
            for c in range(4):
                a = fresh()
                terms.append(a)
                C.extend(([-a,ext(v,c)],[-a,ext(w,c)]))
            C.append([-z,*terms])
            contacts[k] = z
        return contacts[k]
    for v in range(7):
        dom = []
        for m in allowed_links(A,v,e[v],pos):
            z = fresh()
            dom.append(z)
            for w in vs(m):
                C.append([-z,contact(v,w)])
        C.append(dom)
    # fail[v,P] implies that all retained-neighbor colors belong to P.
    # For each late assignment, some failed row must trap its entire open
    # neighborhood in one (target-1)-element set P.
    fail = {}
    for v in range(7):
        for P in range(16):
            if P.bit_count()!=t[v]-1:
                continue
            z = fresh()
            fail[v,P] = z
            for c in range(4):
                if not P>>c&1:
                    C.append([-z,-ext(v,c)])
                    C.extend([-z,-col(w,c)] for w in vs(A[v]&kept))
    late = vs(S)
    clauses = set()
    for cs in product(range(4),repeat=len(late)):
        seen = [0]*7
        for w,c in zip(late,cs):
            for v in vs(A[w]):
                seen[v] |= 1<<c
        clauses.add(tuple(z for (v,P),z in fail.items() if not (seen[v]&~P)))
    C.extend(clauses)
    with Minisat22(bootstrap_with=C) as solver:
        return not solver.solve()

def main():
    all_counts = Counter()
    witnesses = []
    for it,edges in enumerate(shapes):
        A = [0]*7
        for v,w in edges:
            A[v] |= 1<<w
            A[w] |= 1<<v
        A = tuple(A)
        counts = Counter()
        leftovers = []
        for e in product(range(4),repeat=7):
            if any(k+N.bit_count()<2 for k,N in zip(e,A)):
                continue
            pos = sum(1<<v for v in range(7) if e[v])
            if pos.bit_count()<2 or not all(allowed_links(A,v,e[v],pos) for v in range(7)):
                continue
            counts["link_feasible"] += 1
            t = tuple(min(3,k+N.bit_count()) for k,N in zip(e,A))
            if coarse(A,e,t):
                counts["coarse"] += 1
            else:
                why = boundary_impossible(A,e)
                if why:
                    counts[why] += 1
                else:
                    leftovers.append((e,t))
        for e,t in leftovers:
            for S in sorted(range(128),key=int.bit_count):
                if any(exact_local(A,e,t,S,mode) for mode in (False,True)):
                    counts["contact_UNSAT"] += 1
                    witnesses.append((it,e,vs(S)))
                    break
            else:
                counts["unresolved"] += 1
                print("UNRESOLVED local overapproximation",it,e,flush=True)
        all_counts.update(counts)
        print("shape",it,edges,dict(counts),flush=True)
    print("totals for the four shapes",dict(all_counts),"late-set certificates",witnesses,flush=True)
main()
```
