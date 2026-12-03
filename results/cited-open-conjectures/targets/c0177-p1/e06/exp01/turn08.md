```python
from itertools import combinations, permutations
from collections import Counter, defaultdict, deque
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

# Extract ALL seeds, including ones not labelled in the construction.
# A long seed core has no vertex on a triangle: its two core neighbours
# and its satellite port are pairwise nonadjacent, since all core degrees
# are saturated. Thus it is an entire component of the triangle-free
# vertex subgraph. In particular two distinct long cores cannot share paths.
def extract(g):
    tri = {frozenset((i,j,k)) for i in range(len(g)) for j in g[i]
           for k in g[i]&g[j]}
    tv = set().union(*tri) if tri else set()
    def comps(U,adj):
        rem=set(U)
        while rem:
            u=rem.pop(); Q=[u]
            for v in Q:
                new=rem.intersection(adj[v]); rem-=new; Q.extend(new)
            yield frozenset(Q)
    ta=[set() for _ in g]
    for T in tri:
        for i in T: ta[i].update(T-{i})
    bags=list(comps(tv,ta))
    tid={u:j for j,B in enumerate(bags) for u in B}
    candidates=list(tri)+[U for U in comps(set(range(len(g)))-tv,g)
                          if len(U)>=5 and len(U)%2 and all(len(g[u]&U)==2 for u in U)]
    cores=[]; seeds=[]; aim={}
    for U in sorted(candidates,key=lambda s:(len(s),sorted(s))):
        sats=[]
        for u in sorted(U):
            ext=g[u]-U
            if len(ext)!=1: break
            v=next(iter(ext))
            T=frozenset({v}|(g[v]-{u}))
            if T not in tri or T&U or any(T&W for W in sats): break
            sats.append(T)
        else:
            assert all(not U&V for V in cores)
            assert len({tid[next(iter(T))] for T in sats})==len(U)
            for u,T in zip(sorted(U),sats): aim[u]=tid[next(iter(T))]
            cores.append(U); seeds.append(frozenset.union(U,*sats))
    conflict={i:{j for j,V in enumerate(cores) if i!=j and
                 any(g[u]&V for u in U)} for i,U in enumerate(cores)}
    assert all(len(cores[i])==len(cores[j])==3 for i,H in conflict.items() for j in H)
    return cores,seeds,aim,conflict

def make(J,order):
    # Subdivide each named base edge once. Expand EVERY vertex of the
    # resulting graph into a triangle, and attach the free subdivision
    # triangle ports to one new odd cycle in the specified cyclic order.
    ed=sorted(tuple(sorted(e)) for e in J.edges()); t=len(J); n=len(order)
    Q=nx.Graph(); Q.add_nodes_from(range(t+n))
    for j,(a,b) in enumerate(ed):
        if j in order:
            z=t+order.index(j); Q.add_edge(a,z); Q.add_edge(z,b)
        else: Q.add_edge(a,b)
    N=3*len(Q)+n; g=[set() for _ in range(N)]
    def edge(u,v):
        assert u!=v and v not in g[u]
        g[u].add(v); g[v].add(u)
    for u in Q:
        for h in range(3): edge(3*u+h,3*u+(h+1)%3)
    for u,v in Q.edges():
        edge(3*u+sorted(Q[u]).index(v),3*v+sorted(Q[v]).index(u))
    base=3*len(Q)
    for j in range(n):
        edge(base+j,base+(j+1)%n); edge(base+j,3*(t+j)+2)
    assert all(len(a)==3 for a in g)
    return g

def layouts(J,n):
    ed=sorted(tuple(sorted(e)) for e in J.edges())
    group=[tuple(ed.index(tuple(sorted((f[a],f[b])))) for a,b in ed)
           for f in nx.algorithms.isomorphism.GraphMatcher(J,J).isomorphisms_iter()]
    def canon(s):
        i=s.index(min(s)); s=s[i:]+s[:i]
        return min(s,(s[0],)+s[:0:-1])
    seen=set()
    for S in combinations(range(len(ed)),n):
        for p in permutations(S[1:]):
            if p[0]>p[-1]: continue
            row=(S[0],)+p
            if row in seen: continue
            orb={canon(tuple(f[i] for i in row)) for f in group}
            seen.update(orb); yield row,len(orb)

def data(g):
    near=[]
    for i in range(len(g)):
        ds={i:0}; q=deque([i])
        while q:
            u=q.popleft()
            if ds[u]==3: continue
            for v in g[u]:
                if v not in ds: ds[v]=ds[u]+1; q.append(v)
        near.extend((i,j,d) for j,d in ds.items() if i<j)
    return near

def test(g,expect):
    cores,seeds,aim,adj=extract(g)
    assert sorted(map(len,cores))==sorted(expect)
    n=len(g); near=data(g)
    # Construct an SDR-based 3-packing hitting EVERY seed independently
    # of colourability. A maximal independent set of short cores dominates
    # the remaining short cores. Include all long cores. Each chosen core
    # sees >=3 satellite bags, each bag incident to <=3 chosen cores.
    selected=[]
    for i in range(len(cores)):
        if not adj[i].intersection(selected): selected.append(i)
    choices={i:{aim[u]:u for u in sorted(cores[i])} for i in selected}
    cap=Counter(b for i in selected for b in choices[i])
    assert max(cap.values())<=3
    owner={}
    def aug(i,seen):
        for b in choices[i]:
            if b in seen: continue
            seen.add(b)
            if b not in owner or aug(owner[b],seen):
                owner[b]=i; return True
        return False
    assert all(aug(i,set()) for i in selected)
    D0={choices[i][b] for b,i in owner.items()}
    assert all(S&D0 for S in seeds) and not any(i in D0 and j in D0 for i,j,d in near)

    # Now distinguish "hits every seed" from "extends to a colouring".
    # Stages: 1 D is exactly some such SDR; 2 D contains such an SDR;
    # 3 unrestricted. Quantify over ALL maximal independent sets of short
    # cores and ALL distinct-representative choices, not just D0 above.
    x=lambda i,c:4*i+c+1
    rep=lambda i:4*n+1+i
    active=lambda j:5*n+1+j
    F=[[x(i,c) for c in range(4)] for i in range(n)]
    for i in range(n):
        F.extend([-x(i,c),-x(i,b)] for c,b in combinations(range(4),2))
    for i,j,d in near:
        F.extend([-x(i,c),-x(j,c)] for c,h in enumerate((1,1,2,3)) if d<=h)
    F.extend([x(i,3) for i in S] for S in seeds)
    R=[]; fac=defaultdict(list)
    for j,U in enumerate(cores):
        R.append([active(j)]+[active(k) for k in sorted(adj[j])])
        R.extend([-active(j),-active(k)] for k in adj[j] if j<k)
        R.append([-active(j)]+[rep(i) for i in U])
        R.extend([-rep(i),-rep(k)] for i,k in combinations(U,2))
        for i in U:
            R.extend(([-rep(i),active(j)],[-rep(i),x(i,3)]))
            fac[aim[i]].append(i)
    for ids in fac.values(): R.extend([-rep(i),-rep(j)] for i,j in combinations(ids,2))
    only=[[-x(i,3),rep(i)] if i in aim else [-x(i,3)] for i in range(n)]
    for stage,extra in enumerate((R+only,R,[]),1):
        with Solver(name='g4',bootstrap_with=F+extra) as H:
            if not H.solve(): continue
            m=set(H.get_model())
        s=''.join(next('ABCD'[c] for c in range(4) if x(i,c) in m) for i in range(n))
        assert all(s[i]!=s[j] or d>(1,1,2,3)['ABCD'.index(s[i])] for i,j,d in near)
        return stage,s,sorted(D0)
    # Unrestricted UNSAT: produce the requested independent cut certificate.
    on=lambda i:3*n+i+1
    v=lambda i,c:3*i+c+1
    ABC=[[-on(i),v(i,0),v(i,1),v(i,2)] for i in range(n)]
    for i,j,d in near:
        ABC.extend([-v(i,c),-v(j,c)] for c,h in enumerate((1,1,2)) if d<=h)
    cuts=[sorted(S) for S in seeds]
    with Solver(name='g4',bootstrap_with=ABC) as A, Solver(name='g4',bootstrap_with=[
        [-i-1,-j-1] for i,j,d in near]) as H:
        for S in cuts: H.add_clause([i+1 for i in S])
        while H.solve():
            D={i-1 for i in H.get_model() if 1<=i<=n}
            assert not A.solve(assumptions=[on(i) for i in range(n) if i not in D])
            S=sorted(a-on(0) for a in A.get_core()); cuts.append(S)
            H.add_clause([i+1 for i in S])
        assert all(not A.solve(assumptions=[on(i) for i in S]) for S in cuts)
    print("COUNTEREXAMPLE edges",[(i,j) for i,a in enumerate(g) for j in sorted(a) if i<j],
          "ABC-uncolourable sets",cuts,flush=True)
    raise SystemExit

start=monotonic()
for name,J in [('K4',nx.complete_graph(4)),('K33',nx.complete_bipartite_graph(3,3)),
               ('prism',nx.circular_ladder_graph(3))]:
    for k in (5,7,9):
        if k>J.number_of_edges(): continue
        hist=Counter(); weighted=0; ex=None; complete=True
        for row,wt in layouts(J,k):
            s,w,D=test(make(J,row),[3]*len(J)+[k])
            hist[s]+=1; weighted+=wt
            if ex is None or s>ex[0]: ex=(s,row,w,D)
            if monotonic()-start>265: complete=False; break
        if complete:
            from math import comb,factorial
            assert weighted==comb(J.number_of_edges(),k)*factorial(k-1)//2
        print("base",name,"core",k,"complete",complete,"SDR stages",sorted(hist.items()),
              "weighted layouts",weighted,"max-stage example (stage,edge order,colouring,greedy transversal)",
              ex,flush=True)
        if not complete: break
    if monotonic()-start>265: break
```
