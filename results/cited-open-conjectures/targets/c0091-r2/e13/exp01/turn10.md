```python
# Exhaust balanced 5-edge cuts whose two 13-vertex shores are internally
# bridgeless and have five independent, distinct degree-two ports each.
# Suppression gives an 8-vertex bridgeless cubic multigraph with five
# distinct marked edges. Count shore isotypes, not labelled matchings.
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

def edges(G):
    return tuple(sorted(tuple(sorted(e)) for e in G.edges()))

def simple_cubic(n):
    D=[3]*n; es=[]
    def visit(i):
        if i==n:
            G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from(es)
            if nx.is_connected(G) and not list(nx.bridges(G)):yield edges(G)
            return
        for js in combinations([j for j in range(i+1,n) if D[j]],D[i]):
            for j in js:D[j]-=1;es.append((i,j))
            yield from visit(i+1)
            for j in js:D[j]+=1;es.pop()
    yield from visit(0)

def iso_graph(n,E):
    G=nx.Graph();G.add_nodes_from(range(n))
    for (a,b),m in Counter(E).items():G.add_edge(a,b,m=m)
    return G
def gm(G,H):
    return nx.isomorphism.GraphMatcher(G,H,edge_match=lambda a,b:a["m"]==b["m"])
def distinct(n,candidates):
    bins={};out=[]
    for E in candidates:
        G=iso_graph(n,E)
        # Exact isomorphism decides equality; keys are only a speed filter.
        k=(tuple(sorted(Counter(E).values())),tuple(sorted(nx.triangles(G).values())))
        b=bins.setdefault(k,[])
        if not any(gm(G,H).is_isomorphic() for H in b):out.append(E);b.append(G)
    return out

# A parallel pair in a bridgeless kernel of order >2 has distinct external
# neighbours; suppressing the pair gives one edge in a smaller bridgeless
# kernel. The exceptional triple edge starts the induction.
ker={2:[((0,1),)*3]}
for n in (4,6,8):
    cand=[]
    for E in ker[n-2]:
        for e in set(E):
            F=list(E);F.remove(e);u,v=e
            F.extend([(u,n-2),(n-2,n-1),(n-2,n-1),(v,n-1)])
            cand.append(tuple(sorted(tuple(sorted(x)) for x in F)))
    # Connected simple cubic graphs up to eight: canonicalize using their
    # complementary 2-factor representation rather than all vertex labellings.
    def cycletypes(k,lo=3):
        if not k:yield ()
        for t in range(lo,k+1):
            for r in cycletypes(k-t,t):yield (t,)+r
    for ns in cycletypes(n):
        base=set();a=0
        for s in ns:
            for i in range(s):base.add(tuple(sorted((a+i,a+(i+1)%s))))
            a+=s
        def match(rem,M):
            if not rem:
                G=nx.Graph();G.add_edges_from(base|M)
                if nx.is_connected(G) and not list(nx.bridges(G)):
                    cand.append(edges(G))
                return
            u=min(rem)
            for v in rem-{u}:
                if (u,v) not in base:match(rem-{u,v},M|{(u,v)})
        match(set(range(n)),set())
    ker[n]=distinct(n,set(cand))
print("bridgeless cubic multigraph kernels by order:",{n:len(v) for n,v in ker.items()},flush=True)

shores=[]
for E in ker[8]:
    G=iso_graph(8,E);aut=list(gm(G,G).isomorphisms_iter())
    done=set()
    for I in combinations(range(12),5):
        S=set(I);rest=[e for i,e in enumerate(E) if i not in S]
        if len(set(rest))!=7:continue  # shore must be simple
        marked=[E[i] for i in I]
        key=min(tuple(sorted(tuple(sorted((p[u],p[v]))) for u,v in marked)) for p in aut)
        if key in done:continue
        done.add(key)
        H=nx.Graph();H.add_nodes_from(range(13));H.add_edges_from(rest)
        for t,(a,b) in enumerate(marked,8):H.add_edges_from([(a,t),(t,b)])
        assert nx.is_connected(H) and not list(nx.bridges(H))
        assert [H.degree(i) for i in range(13)]==[3]*8+[2]*5
        shores.append(H)
print("independent-port 13-shore isotypes:",len(shores),flush=True)

# Work initially with disjoint binary palettes on the two ends of the cut.
# A 16x16 matrix suffices after separately swapping 0/1 and 2/3. In each
# coordinate the leading bit is zero. A 1-bit is set only by an exact SAT
# witness, checked below directly against every edge and open neighbourhood.
W=[(0,)+s for s in product(range(2),repeat=4)]
def sig(G):
    def x(v,i):return 1+4*v+i
    C=[]
    for v in range(18):
        C.append([x(v,i) for i in range(4)])
        C.extend([[-x(v,i),-x(v,j)] for i,j in combinations(range(4),2)])
    H=G.copy();H.add_edges_from((8+i,13+i) for i in range(5))
    for u,v in H.edges:C.extend([[-x(u,i),-x(v,i)] for i in range(4)])
    for v in G:
        a,b,c=H[v]
        C.extend([[-x(a,i),-x(b,i),-x(c,i)] for i in range(4)])
        C.extend([[-x(a,i),-x(b,j),-x(c,k)] for i,j,k in permutations(range(4),3)])
    m=0
    with Solver(name="g4",bootstrap_with=C) as S:
        for i,P in enumerate(W):
            left=[x(8+j,a) for j,a in enumerate(P)]
            for j,Q in enumerate(W):
                if S.solve(assumptions=left+[x(13+t,2+b) for t,b in enumerate(Q)]):
                    M=set(S.get_model())
                    w=[next(k for k in range(4) if x(v,k) in M) for v in range(18)]
                    assert all(w[u]!=w[v] for u,v in H.edges)
                    assert all(len({w[u] for u in H[v]})==2 for v in G)
                    m|=1<<(16*i+j)
    return m

masks=[sig(H) for H in shores]
FULL=(1<<16)-1
def hasrow(m):return any((m>>(16*i))&FULL==FULL for i in range(16))
def allcols(m):
    q=0
    for i in range(16):q|=(m>>(16*i))&FULL
    return q==FULL
print("shore counts by (has universal inside word, accepts every outside word):",
      dict(Counter((hasrow(m),allcols(m)) for m in masks)),flush=True)

# Compare every labelled port bijection, not merely matching colour orbits.
acts=[]
for s in permutations(range(5)):
    f=[]
    for w in W:
        t=tuple(w[i]^w[s[0]] for i in s)
        f.append(W.index(t))
    acts.append(f)
def tr(m):
    return sum(1<<(16*j+i) for i in range(16) for j in range(16) if m>>(16*i+j)&1)
def perm(m,f):
    out=0
    while m:
        b=m&-m;i,j=divmod(b.bit_length()-1,16);m^=b
        out|=1<<(16*f[i]+f[j])
    return out

# Universal row of A and all columns of B already guarantee closure in
# that direction. Only explicitly multiply the remaining relation types.
types=Counter(masks)
nontrivial=Counter();bad=0;badtypes=Counter()
for b,nb in types.items():
    check=[(a,na) for a,na in types.items()
           if not ((hasrow(a) and allcols(b)) or (hasrow(b) and allcols(a)))]
    if not check:continue
    oriented=Counter(perm(tr(b),f) for f in acts)
    for a,na in check:
        missing=sum(z for r,z in oriented.items() if not a&r)
        if missing:
            bad+=na*nb*missing
            badtypes[(a.bit_count(),b.bit_count())]+=na*nb*missing
print("ordered shore-isotype / bijection choices; certified at four; unresolved by binary seam:",
      120*len(shores)**2,120*len(shores)**2-bad,bad,flush=True)
print("unresolved by binary matrix sizes (first 25):",badtypes.most_common(25))
```
