```python
import itertools as I
from functools import lru_cache, reduce
from operator import or_
from collections import Counter, defaultdict
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Independently reconstruct the arbitrary-depth invariant for nonbare pieces.
# Then test which larger adjacent-port leaves can be substituted into that
# SAME invariant, in arbitrary mixtures and at arbitrary depths.
T=monotonic()
O=tuple(I.permutations(range(3))); E=((0,1),(0,2),(1,2)); R=(1,1,2,3)
K=lambda t:t//12
C=lambda t:t//4%3
D=lambda t:t%4
L=tuple(12*k+4*c+d for k in range(4) for c in ((0,) if k==2 else (1,2))
        for d in ((0,) if k==3 else (1,2,3)))
U=list(I.product(L,repeat=3)); ix={s:i for i,s in enumerate(U)}
def meet(t,u): return K(t)!=K(u) and C(t)+C(u)>=2 and D(t)+D(u)>=3
def dom(t,u): return K(t)==K(u) and C(t)>=C(u) and D(t)>=D(u)
def flip(s): return tuple(t+12 if K(t)==0 else t-12 if K(t)==1 else t for t in s)
def geom(g,p): return sum(int(g.has_edge(p[i],p[j]))<<k for k,(i,j) in enumerate(E))
def adj(j,a,b): return (j>>E.index(tuple(sorted((a,b)))))&1
def pg(j,o): return sum(adj(j,o[a],o[b])<<k for k,(a,b) in enumerate(E))
def perm(s,o): return tuple(s[i] for i in o)
def plain_cnf(g):
    ds=dict(nx.all_pairs_shortest_path_length(g)); f=[]
    for v in g:
        q=[4*v+c+1 for c in range(4)]; f.append(q)
        f.extend([-x,-y] for x,y in I.combinations(q,2))
        for w in g:
            if w>v: f.extend([-q[c],-(4*w+c+1)] for c,r in enumerate(R) if ds[v][w]<=r)
    return ds,f

def profiles(g,p):
    ds,f=plain_cnf(g); h={}; top=4*(max(g)+1)
    for i,x in enumerate(p):
        for c,r in ((2,2),(3,3)):
            for k in range(1,r+1):
                top+=1; h[i,c,k]=top
                near=[4*v+c+1 for v in g if ds[x][v]<k]
                f.extend([-top,-w] for w in near); f.append(near+[top])
    with Solver(name='g4',bootstrap_with=f) as s:
        while s.solve():
            m=set(s.get_model())
            a=tuple(12*next(c for c in range(4) if 4*x+c+1 in m)
                    +4*sum(h[i,2,k] in m for k in (1,2))
                    +sum(h[i,3,k] in m for k in (1,2,3)) for i,x in enumerate(p))
            for w in {a,flip(a)}:
                cl=[-(4*x+K(t)+1) for x,t in zip(p,w)]
                for i,t in enumerate(w):
                    if C(t)<2: cl.append(h[i,2,C(t)+1])
                    if D(t)<3: cl.append(h[i,3,D(t)+1])
                s.add_clause(cl)
            yield a,flip(a)

below={t:tuple(u for u in L if dom(t,u)) for t in L}
@lru_cache(None)
def down(s): return sum(1<<ix[u] for u in I.product(*(below[t] for t in s)))
def mask(W): return reduce(or_,map(down,W),0)
up=[sum(1<<ix[s[:i]+(u,)+s[i+1:]] for i in range(3) for u in L if dom(u,s[i])
        and D(u)+C(u)==D(s[i])+C(s[i])+1) for s in U]
def maximal(m): return tuple(s for i,s in enumerate(U) if m>>i&1 and not m&up[i])
def exact(g,p): return mask(w for pair in profiles(g,p) for w in pair),geom(g,p)
P=nx.petersen_graph(); pp=tuple(sorted(P[0])); P.remove_node(0)
S={'P':exact(P,pp)}
for n in (43,572,574,576,577,578):
    g=nx.graph_atlas(n); p=tuple(v for v in g if g.degree(v)==2); S[str(n)]=exact(g,p)

A=[]; G=[]; M=[]
@lru_cache(None)
def reg(m,j):
    i=len(A); A.append(np.array(maximal(m),dtype=np.int32)); G.append(j); M.append(m)
    return i
def variants(m,j):
    w=maximal(m)
    return tuple(sorted({reg(mask(perm(s,o) for s in w),pg(j,o)) for o in O}))
cats=[variants(m,j) for m,j in S.values()]
primitive={M[i] for cat in cats for i in cat}

@lru_cache(None)
def ok(i,j,adjacent_third):
    a=A[i][:,1,None]; b=A[j][None,:,0]
    v=(K(a)!=K(b))&(C(a)+C(b)>=2)&(D(a)+D(b)>=3)
    if adjacent_third: v &= (K(A[i][:,0,None])!=3)|(K(A[j][None,:,1])!=3)
    return v
@lru_cache(None)
def pd(z):
    s=(z//2304,z//48%48,z%48)
    return tuple(down(perm(s,o)) for o in O)
def combine(ids):
    r,s,t=ids
    f=ok(r,s,G[t]&1)[:,:,None]&ok(s,t,G[r]&1)[None,:,:]&ok(t,r,G[s]&1).T[:,None,:]
    sel=np.nonzero(f); w=[A[i][j] for i,j in zip(ids,sel)]
    z=np.zeros(len(sel[0]),np.int32)
    for i,e in enumerate(w):
        a=e[:,2]; d=D(a)
        if adj(G[ids[i]],2,0): d=np.minimum(d,np.where(K(w[(i-1)%3][:,1])==3,2,3))
        if adj(G[ids[i]],2,1): d=np.minimum(d,np.where(K(w[(i+1)%3][:,0])==3,2,3))
        z=z*48+12*K(a)+4*C(a)+d
    m=[0]*6
    for v in np.unique(z).tolist():
        for i,k in enumerate(pd(v)): m[i]|=k
    return m

B=None; seen=set()
for rnd in range(10):
    cls=cats if B is None else cats+[variants(B,0)]
    new=(1<<len(U))-1 if B is None else B
    counts=Counter()
    for xyz in I.combinations_with_replacement(range(len(cls)),3):
        for ids in I.product(*(cls[i] for i in xyz)):
            if ids in seen: continue
            seen.add(ids); counts['fresh']+=1
            mm=combine(ids)
            if any(m&mm[0]==m for m in primitive): continue
            if B is not None and B&mm[0]==B: continue
            for m in mm: new&=m
            counts['intersection']+=1
    print("induction",rnd,dict(counts),"common requirements",new.bit_count(),flush=True)
    if new==B: break
    assert new; B=new
else: raise RuntimeError("no fixed point")
assert B.bit_count()==128 and len(variants(B,0))==1

# In a composition tree without bare leaves, the outside at every cut
# has three DISTINCT, NONADJACENT ports. It is the Petersen cap or consists
# of the previous outside and two nonbare siblings. Test every outside word
# (even ones no outside realizes), quotienting only the global A/B swap.
out=[s for s in U if next((K(t) for t in s if K(t)<2),0)==0]
one=[{t:sum(1<<j for j,s in enumerate(out) if meet(t,s[i])) for t in L} for i in range(3)]
def dmask(s): return sum((K(s[i])==K(s[j])==3)<<k for k,(i,j) in enumerate(E))
geook=[sum(1<<j for j,s in enumerate(out) if dmask(s)&g==0) for g in range(8)]
@lru_cache(None)
def accepts(s): return one[0][s[0]]&one[1][s[1]]&one[2][s[2]]
def relation(W,j): return reduce(or_,map(accepts,W),0)&geook[j]
ref=[]
for name,cat in zip(list(S)+['invariant'],cats+[variants(B,0)]):
    for i in cat: ref.append((relation(maximal(M[i]),G[i]),name))
ref.sort(key=lambda v:v[0].bit_count())
capwords=set(maximal(S['P'][0]))
capmask=sum(1<<j for j,s in enumerate(out) if s in capwords)
assert all(m&capmask for m,n in ref)
print("universal outside tests",len(out),"oriented references",len(ref),
      "invariant maximal words",len(maximal(B)),"invariant cap matches mod low swap",
      (relation(maximal(B),0)&capmask).bit_count(),flush=True)

# A Hamiltonian cubic graph is a fixed labelled cycle plus a matching of
# non-cycle edges. Root 0 lies in a triangle iff at least one of these three
# chords is present. Count each matching once, BEFORE reflection reduction.
def rooted_matchings(n):
    chords=sorted({tuple(sorted(x)) for x in ((n-1,1),(0,2),(0,n-2))})
    mate=[-1]*n
    def fill():
        v=next((x for x in range(n) if mate[x]<0),n)
        if v==n:
            yield tuple(mate); return
        for w in range(v+1,n):
            if mate[w]<0 and (w-v) not in (1,n-1):
                mate[v]=w; mate[w]=v; yield from fill(); mate[v]=mate[w]=-1
    for i,(v,w) in enumerate(chords):
        mate[v]=w; mate[w]=v
        for m in fill():
            if any(m[x]==y for x,y in chords[:i]): continue
            rev=tuple((-m[-x%n])%n for x in range(n))
            if m<=rev: yield m,1+int(m!=rev)
        mate[v]=mate[w]=-1

def rooted_key(g):
    # Isomorphism-invariant bin only; always confirm with rooted isomorphism.
    a=nx.to_numpy_array(g,nodelist=list(range(len(g))),dtype=np.int64)
    w=a; data=[]
    for k in range(2,9):
        w=w@a
        if k>=3: data.extend((w.diagonal().tolist(),w[0].tolist()))
    return tuple(sorted(zip(*data)))
def classify(g):
    p=tuple(sorted(g[0])); h=g.copy(); h.remove_node(0)
    assert nx.is_connected(h)
    j=geom(h,p); m=0
    for a,b in profiles(h,p):
        m|=(accepts(a)|accepts(b))&geook[j]
        cmp=next((name for t,name in ref if t&m==t),None)
        if cmp is not None: return cmp,None
    if not m&capmask:
        return 'CAP FAILURE',None
    return 'not simulated',min((t&~m).bit_count() for t,name in ref)
allhard=[]; totals=Counter()
for n in (4,6,8,10,12,14):
    bins=defaultdict(list); labelled=Counter(); rooted=Counter(); misses=[]
    nm=nx.algorithms.isomorphism.categorical_node_match('root',False)
    for m,wt in rooted_matchings(n):
        g=nx.cycle_graph(n); g.add_edges_from((v,w) for v,w in enumerate(m) if v<w)
        nx.set_node_attributes(g,{0:True},'root')
        bucket=bins[rooted_key(g)]
        for old,status in bucket:
            if nx.is_isomorphic(g,old,node_match=nm): break
        else:
            status,gap=classify(g); bucket.append((g,status)); rooted[status]+=1
            if status=='CAP FAILURE':
                print("full-distance CNF required for",n,m,flush=True); raise SystemExit
            if gap is not None:
                misses.append((gap,m)); allhard.append((gap,n,m))
        labelled[status]+=wt
    a=rooted['not simulated']; b=labelled['not simulated']
    print("Hamiltonian order",n,"rooted isomorphism types",sum(rooted.values()),"arbitrary-depth covered",
          sum(rooted.values())-a,"cycle-labelled matchings",sum(labelled.values()),"covered",sum(labelled.values())-b,
          "reference breakdown by rooted type",dict(rooted),"largest uncovered comparison gap",
          max(misses,default=None),flush=True)
    totals.update(rooted)

# Exercise the largest actual failures of the stronger substitution test at
# depth 3. Nodes use all three child orientations shown below and never mix
# colouring witnesses from different extensions. Use the expanded graph,
# not the interface calculation, for these final SAT instances.
def branch(parts,orders):
    h=nx.Graph(); q=[]
    for (g,p),o in zip(parts,orders):
        mp={v:len(h)+i for i,v in enumerate(sorted(g))}
        h.add_nodes_from(mp.values()); h.add_edges_from((mp[x],mp[y]) for x,y in g.edges)
        q.append(tuple(mp[p[i]] for i in o))
    h.add_edges_from((q[i][1],q[(i+1)%3][0]) for i in range(3))
    return h,tuple(a[2] for a in q)
def closed(f,o):
    h,p=f; h=h.copy(); mp={v:len(h)+i for i,v in enumerate(sorted(P))}
    h.add_edges_from((mp[x],mp[y]) for x,y in P.edges)
    h.add_edges_from((p[i],mp[pp[o[i]]]) for i in range(3))
    return h
def verify(g):
    assert nx.is_connected(g) and all(d==3 for _,d in g.degree())
    ds,f=plain_cnf(g)
    with Solver(name='m22',bootstrap_with=f) as s:
        if s.solve():
            m=set(s.get_model())
            w={v:next(c for c in range(4) if 4*v+c+1 in m) for v in g}
            md=tuple(min((ds[x][y] for x,y in I.combinations(g,2) if w[x]==w[y]==c),default=10000)
                     for c in range(4))
            assert all(d>r for d,r in zip(md,R))
            return md
    with Solver(name='g4',bootstrap_with=f) as s: assert not s.solve()
    print("INDEPENDENT FULL-DISTANCE UNSAT",len(g),len(f),sorted(tuple(sorted(e)) for e in g.edges),flush=True)
    raise SystemExit
hard=sorted(allhard,reverse=True)[:3]; fr=[]
for gap,n,m in hard:
    g=nx.cycle_graph(n); g.add_edges_from((i,x) for i,x in enumerate(m) if i<x)
    p=tuple(sorted(g[0])); g.remove_node(0); fr.append((g,p))
if len(fr)==3:
    for depth in (1,2,3):
        fr=[branch(fr[i:]+fr[:i],tuple(O[(2*j+i+depth)%6] for j in range(3))) for i in range(3)]
    print("depth-three residual experiment, leaves (gap,n,mate)",hard,flush=True)
    for i,f in enumerate(fr):
        ds=[verify(closed(f,o)) for o in O]
        print("actual depth-three root",i,"capped order",len(f[0])+9,"six full-distance minima",ds,flush=True)
print("pooled rooted type counts",dict(totals),"elapsed",round(monotonic()-T,1))
```
