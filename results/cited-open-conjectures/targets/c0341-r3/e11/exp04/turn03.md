```python
import itertools as it
import math
from collections import Counter
from fractions import Fraction
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from pysat.solvers import Solver
from pysat.card import CardEnc, ITotalizer

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
L = (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
eid = {e:i for i,e in enumerate(E)}
def edge(u,v):
    return eid[tuple(sorted((u,v)))]
B = [(v,a,b) for v in range(12) for a,b in it.combinations(sorted(G[v]),2) if G.has_edge(a,b)]
cycles = []
def visit(p,d):
    for w in G[p[-1]]:
        h = d + L[edge(p[-1],w)]
        if w == p[0] and len(p)>=3 and p[1]<p[-1] and h<=7 and h%2:
            assert h==7
            cycles.append(tuple(p))
        elif w>p[0] and w not in p and h<7:
            visit(p+[w],h)
for v in range(12):
    visit([v],0)
assert len(cycles)==len(set(cycles))==34
hits = []
for C in cycles:
    H = {1+edge(C[i-1],v) for i,v in enumerate(C)}
    for j,(v,a,b) in enumerate(B,31):
        if v in C:
            i=C.index(v)
            if len({a,b}&{C[i-1],C[(i+1)%len(C)]})==1:
                H.add(j)
    hits.append(H)

def minrepair(r):
    with Solver(name='g4',bootstrap_with=[sorted(H) for H in hits]) as m:
        for i in range(12):
            for a,b in it.combinations(range(31+5*i,36+5*i),2):
                m.add_clause([-a,-b])
        with ITotalizer(lits=list(range(31,91)),ubound=4,top_id=90) as ts:
            m.append_formula(ts.cnf.clauses)
            with ITotalizer(lits=list(range(1,31)),ubound=15,top_id=ts.top_id) as te:
                m.append_formula(te.cnf.clauses)
                m.append_formula(CardEnc.atleast(list(range(31,91)),bound=r,top_id=te.top_id).clauses)
                for d in range(16):
                    if m.solve(assumptions=[-ts.rhs[r],-te.rhs[d]]):
                        A={i for i in m.get_model() if 1<=i<=90}
                        assert all(A&H for H in hits)
                        assert len(A)==r+d and sum(i<=30 for i in A)==d
                        return A
    raise AssertionError("no repair")

def stretches_for(split):
    # Disjoint branches: in an uncovered cycle select the first allowed
    # edge belonging to the eventual transversal. Each selected edge
    # must keep at least one private cycle throughout the search.
    R=[sum(1<<(i-1) for i in H if i<=30) for H in hits if not H&split]
    cov=[sum(1<<j for j,C in enumerate(R) if (C>>i)&1) for i in range(30)]
    def gen(unhit,avail,sel,once):
        if any(not (cov[i]&once) for i in sel):
            return
        if not unhit:
            yield tuple(sorted(sel))
            return
        best=None
        h=unhit
        while h:
            bit=h&-h; h-=bit
            opts=R[bit.bit_length()-1]&avail
            if not opts: return
            if best is None or opts.bit_count()<best.bit_count(): best=opts
        while best:
            bit=best&-best; best-=bit; avail^=bit; i=bit.bit_length()-1
            yield from gen(unhit&~cov[i],avail,sel+(i,),(once&~cov[i])|(unhit&cov[i]))
    return list(gen((1<<len(R))-1,(1<<30)-1,(),0))

def paths_for(A):
    splits=[B[i-31] for i in sorted(A) if i>30]
    port={(v,u):v for v in G for u in G[v]}
    for j,(v,a,b) in enumerate(splits,12):
        port[v,a]=port[v,b]=j
    paths=[(port[u,v],port[v,u],L[i]+2*(i+1 in A)) for i,(u,v) in enumerate(E)]
    paths.extend((v,j,2) for j,(v,a,b) in enumerate(splits,12))
    return splits,12+len(splits),paths

def ints(xs):
    f=[Fraction(float(x)).limit_denominator(100000) for x in xs]
    d=math.lcm(*(x.denominator for x in f))
    return d,[int(x*d) for x in f]

def price(A):
    splits,nt,paths=paths_for(A)
    n=nt; G1=nx.Graph(); listed=[]
    masks=np.arange(1<<nt,dtype=np.int32)
    for u,v,l in paths:
        I=tuple(range(n,n+l-1)); n+=len(I)
        nx.add_path(G1,(u,*I,v)); listed.append((u,v,I))
        if not I: masks=masks[(((masks>>u)&(masks>>v))&1)==0]
    masks=masks.tolist()
    assert nx.check_planarity(G1)[0] and len(G1)==n
    lift=nx.Graph()
    for u,v in G1.edges:
        lift.add_edge((u,0),(v,1)); lift.add_edge((u,1),(v,0))
    og=min(nx.shortest_path_length(lift,(v,0),(v,1)) for v in G1)
    assert og>=9

    # Full independent-set dual, one unrestricted nonnegative weight per
    # vertex. Each auxiliary variable bounds all interior weights for
    # one private path with a specified terminal selection.
    rows=[]; rhs=[]; nv=n; pp=[]
    for u,v,I in listed:
        if not I: continue
        states=[]
        for z in range(4):
            choices={b for b in range(1<<len(I)) if not b&(b<<1)
                     and not ((z&1) and (b&1))
                     and not ((z&2) and (b>>(len(I)-1)))}
            sets=[tuple(w for i,w in enumerate(I) if b>>i&1)
                  for b in sorted(choices) if not any((b|(1<<i)) in choices
                  for i in range(len(I)) if not (b>>i&1))]
            t=nv; nv+=1
            for J in sets:
                rows.append([(w,1) for w in J]+[(t,-1)]); rhs.append(0)
            states.append((t,sets))
        pp.append((u,v,states))
    offset=len(rows)
    for b in masks:
        row=[(v,1) for v in range(nt) if b>>v&1]
        for u,v,S in pp:
            row.append((S[((b>>u)&1)+2*((b>>v)&1)][0],1))
        rows.append(row); rhs.append(1)
    ri=[]; ci=[]; data=[]
    for i,row in enumerate(rows):
        for j,c in row: ri.append(i); ci.append(j); data.append(c)
    M=coo_matrix((data,(ri,ci)),shape=(len(rows),nv)).tocsr()
    res=linprog([-1]*n+[0]*(nv-n),A_ub=M,b_ub=rhs,bounds=(0,None),method="highs-ds")
    assert res.success,res.message

    _,w=ints(res.x[:n])
    g=math.gcd(*w); w=[x//g for x in w]
    assert min(w)>=0
    values=[(u,v,[max(sum(w[i] for i in J) for J in sets) for _,sets in S]) for u,v,S in pp]
    W=sum(w)
    alpha=max(sum(w[v] for v in range(nt) if b>>v&1)
              +sum(val[((b>>u)&1)+2*((b>>v)&1)] for u,v,val in values) for b in masks)

    # Convert the LP multipliers to an exact coloring on the terminals.
    # Trim excess incidences, then check extension separately on every path.
    D,y=ints(-res.ineqlin.marginals)
    assert min(y)>=0
    colors=Counter({b:k for b,k in zip(masks,y[offset:]) if k})
    H=sum(colors.values())
    for v in range(nt):
        bit=1<<v
        excess=sum(c for b,c in colors.items() if b&bit)-D
        assert excess>=0
        for b in sorted(colors):
            if excess and b&bit:
                t=min(excess,colors[b]); excess-=t
                colors[b]-=t; colors[b^bit]+=t
        assert excess==0
    colors=+colors
    g=math.gcd(D,*colors.values())
    D//=g; H//=g; colors={b:c//g for b,c in colors.items()}
    for v in range(nt):
        assert sum(c for b,c in colors.items() if b>>v&1)==D
    for u,v,l in paths:
        both=sum(c for b,c in colors.items() if (b>>u)&(b>>v)&1)
        assert (both if l%2 else D-both)<=(l//2)*(H-2*D)
    assert W*D==alpha*H and 3*W<=7*alpha
    print("splits",splits,"stretch indices",sorted(i-1 for i in A if i<=30),
          "n,m,og", (n,G1.number_of_edges(),og),
          "W,A,chi,3W-7A",(W,alpha,str(Fraction(W,alpha)),3*W-7*alpha),
          flush=True)
    print("lower (vertex,weight)",[(i,z) for i,z in enumerate(w) if z],
          "upper (a,b)",(H,D),"terminal columns (mask,multiplicity)",sorted(colors.items()),flush=True)

for r in range(1,5):
    A=minrepair(r)
    split={i for i in A if i>30}
    profiles=stretches_for(split)
    assert len(profiles)==len(set(profiles))
    d=len(A)-r
    assert min(map(len,profiles))==d
    assert tuple(sorted(i-1 for i in A if i<=30)) in profiles
    print("split count",r,"global minimum stretches",d,
          "all minimal stretch sets BY SIZE for this split choice",sorted(Counter(map(len,profiles)).items()),
          flush=True)
    price(A)
```
