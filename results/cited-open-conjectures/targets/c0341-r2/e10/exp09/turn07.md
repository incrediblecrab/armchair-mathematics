```python
from itertools import combinations, product
from functools import reduce
from fractions import Fraction
from math import lcm
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from pysat.solvers import Solver

def edge(u,v):
    return tuple(sorted((u,v)))
def boundary(p):
    return [edge(x,y) for x,y in zip(p,p[1:]+p[:1])]
def pentagons(g):
    out=set()
    def walk(p):
        if len(p)==5:
            if p[1]<p[-1] and g.has_edge(p[-1],p[0]):
                out.add(tuple(sorted(boundary(p))))
            return
        for v in g[p[-1]]:
            if v>p[0] and v not in p:
                walk(p+[v])
    for u in g:
        walk([u])
    return sorted(out)

G=nx.dodecahedral_graph()
faces=[(0,1,2,3,19),(0,1,8,9,10),(0,10,11,18,19)]
B=sorted({e for f in faces for e in boundary(f)})
def placement(f,a):
    return [f[(a+i-4)%5] for i in range(5)]

# Resolve the three exceptions to the marked-center shortcut from turn 6.
# They are equivalent under a root-fixing core automorphism.
exceptions=[((0,1,4),0),((1,0,1),1),((4,4,0),2)]
def signature(ori,j):
    return frozenset((frozenset(f),f[a],i==j)
                     for i,(f,a) in enumerate(zip(faces,ori)))
sig=signature(*exceptions[0])
images=set()
for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
    if p[0]==0:
        images.add(frozenset((frozenset(p[v] for v in f),p[c],b) for f,c,b in sig))
assert all(signature(o,j) in images for o,j in exceptions)
ori,j=exceptions[0]
zs=[placement(f,a) for f,a in zip(faces,ori)]
rows=[[B.index(e) for e in boundary(z)] for z in zs]
def strength(r):
    return 0 if r in (8,16,24) else (2 if r>=25 else 1)
cases=[]
for m in range(4096):
    rs=[sum(((m>>b)&1)<<i for i,b in enumerate(row)) for row in rows]
    h=tuple(map(strength,rs))
    if min(rs)>0 and h[0]==2 and max(h[1:])<2:
        cases.append((m,h))
mins=[]
for m,h in sorted(cases,key=lambda t:(t[0].bit_count(),-sum(t[1]))):
    if not any((q&m)==q and all(b>=a for a,b in zip(h,g)) for q,g in mins):
        mins.append((m,h))
col=[sum(1<<i for i in p) for p in combinations(range(5),2)]
def x(v,a):
    return 1+10*v+a
with Solver(name="g4") as S:
    for v in G:
        S.add_clause([x(v,a) for a in range(10)])
        for a,b in combinations(range(10),2):
            S.add_clause([-x(v,a),-x(v,b)])
    S.add_clause([x(0,0)])
    for u,v in G.edges:
        e=edge(u,v)
        for a,b in product(range(10),repeat=2):
            if col[a]&col[b]:
                S.add_clause([-x(u,a),-x(v,b)]+([201+B.index(e)] if a!=b and e in B else []))
    for j,z in enumerate(zs):
        for a,b,c in product(range(10),repeat=3):
            clause=[-x(z[0],a),-x(z[3],b),-x(z[4],c)]
            if not col[a]&col[b]:
                S.add_clause(clause+[-(213+2*j)])
            if not (col[a]&col[b] and (a==b or col[c]&(col[a]|col[b]))):
                S.add_clause(clause+[-(214+2*j)])
    for m,h in mins:
        ass=[-201-i for i in range(12) if not m>>i&1]
        ass += [212+2*j+a for j,a in enumerate(h) if a]
        assert S.solve(assumptions=ass),(m,h)
        pos=set(S.get_model())
        t=[next(a for a in range(10) if x(v,a) in pos) for v in range(20)]
        for u,v in G.edges:
            e=edge(u,v)
            assert t[u]!=t[v] and (not col[t[u]]&col[t[v]] or e in B and m>>B.index(e)&1)
        for z,a in zip(zs,h):
            l,r,c=(col[t[z[i]]] for i in (0,3,4))
            assert not a or l&r and (a==1 or l==r or c&(l|r))
print("Exceptional orbit: actual rim patterns, undominated patterns, failures:",
      len(cases),len(mins),0,flush=True)

# Exact LP envelope within the same 38-vertex seeds when the weights are
# supported on one disk. Its 11 vertices induce A, so the projected
# independent-set constraints are exactly those of A. Compute separately
# for each exact number of repairs on its rim, then lift optima to actual
# globally minimal F with both other rims hit twice whenever possible.
rim=boundary(list(range(5)))
inner=[(0,10),(3,10),(4,5),(5,6),(5,9),(6,7),(6,10),(7,8),(8,9),(9,10)]
E=rim+inner
A=nx.Graph(E)
H=[sum(1<<E.index(e) for e in c) for c in pentagons(A)]
ind=list(nx.find_cliques(nx.complement(A)))
mat=np.array([[int(v in I) for v in range(11)] for I in ind],dtype=np.int64)
def integerize(v):
    a=[Fraction(float(x)).limit_denominator(10000) for x in v]
    den=reduce(lcm,(x.denominator for x in a),1)
    return np.array([int(x*den) for x in a],dtype=np.int64),den
def optimize(d):
    d=np.array(d,dtype=np.int64)
    res=linprog(-d,A_ub=mat,b_ub=np.ones(len(mat)),bounds=(0,None),method="highs-ds")
    assert res.success
    w,M=integerize(res.x)
    y,Q=integerize(-res.ineqlin.marginals)
    w[d==0]=0
    assert min(w)>=0 and max(mat@w)==M and min(y)>=0 and min(y@mat-Q*d)>=0
    value=Fraction(int(d@w),M)
    assert value==Fraction(int(sum(y)),Q)
    return value,w,M

objectives=[{} for _ in range(6)]
for r in range(1,32):
    unmet=[c>>5 for c in H if not c&r]
    dest=objectives[r.bit_count()]
    for s in range(1024):
        if not all(c&s for c in unmet) or not all(
                any(c&s==1<<i for c in unmet) for i in range(10) if s>>i&1):
            continue
        f=r+(s<<5)
        repaired=[e for i,e in enumerate(E) if f>>i&1]
        for endpoints in product(*repaired):
            d=[2]*11
            for v in endpoints:
                d[v]=max(0,d[v]-1)
            dest.setdefault(tuple(d),f)

winners={}
for k in range(1,6):
    dest=objectives[k]
    present=np.zeros((3,)*11,dtype=bool)
    present[tuple(np.array(list(dest)).T)]=True
    upper=present.copy()
    for ax in range(11):
        upper=np.flip(np.maximum.accumulate(np.flip(upper,ax),axis=ax),ax)
    nondominated=present.copy()
    for ax in range(11):
        left=[slice(None)]*11
        left[ax]=slice(0,2)
        right=left.copy()
        right[ax]=slice(1,3)
        nondominated[tuple(left)] &= ~upper[tuple(right)]
    best=Fraction(0)
    win=[]
    for d in zip(*np.nonzero(nondominated)):
        val,w,M=optimize(d)
        if val>=best:
            if val>best:
                best,win=val,[]
            f=dest[d]
            C=sum(min(int(w[u]),int(w[v])) for i,(u,v) in enumerate(E) if f>>i&1)
            if Fraction(2*int(sum(w))-C,M)==val:
                win.append((f,w,M,C))
    assert win
    winners[k]=(best,win)
    print("rim hits, distinct objectives, undominated LPs, exact envelope:",
          k,len(dest),int(nondominated.sum()),best,flush=True)

def full_solver(ori):
    K=G.copy()
    disks=[]
    for j,(f,a) in enumerate(zip(faces,ori)):
        z=placement(f,a)+list(range(20+6*j,26+6*j))
        disks.append(z)
        K.add_edges_from((z[u],z[v]) for u,v in inner)
    ed=sorted(edge(*e) for e in K.edges)
    ix={e:i+1 for i,e in enumerate(ed)}
    cycles=[{ix[e] for e in c} for c in pentagons(K)]
    S=Solver(name="g4")
    fresh=len(ed)
    for c in cycles:
        S.add_clause(list(c))
    for i in range(1,len(ed)+1):
        flags=[]
        for c in cycles:
            if i in c:
                fresh+=1
                flags.append(fresh)
                for j in c-{i}:
                    S.add_clause([-fresh,-j])
        S.add_clause([-i]+flags)
    for f in faces[1:]:
        rr=[ix[e] for e in boundary(f)]
        for i in rr:
            S.add_clause([j for j in rr if i!=j])
    return K,disks[0],ed,ix,cycles,S

left=set(winners)
for ori in product(range(5),repeat=3):
    K,z,ed,ix,cycles,S=full_solver(ori)
    for k in sorted(left):
        val,ws=winners[k]
        for mask,w,M,C in ws:
            ass=[ix[edge(z[u],z[v])]*(1 if mask>>i&1 else -1) for i,(u,v) in enumerate(E)]
            if not S.solve(assumptions=ass):
                continue
            pos=set(S.get_model())
            idx={i for i in range(1,len(ed)+1) if i in pos}
            assert all(c&idx for c in cycles) and all(any(c&idx=={i} for c in cycles) for i in idx)
            F=[ed[i-1] for i in sorted(idx)]
            weights={v:int(a) for v,a in zip(z,w) if a}
            assert C==sum(min(weights.get(u,0),weights.get(v,0)) for u,v in F)
            assert max(sum(weights.get(v,0) for v in I)
                       for I in nx.find_cliques(nx.complement(K.subgraph(z))))==M
            W=sum(weights.values())
            assert Fraction(2*W-C,M)==val
            print("Lift:",k,"ori",ori,"rim hits",[len(set(F)&set(boundary(f))) for f in faces],
                  "(W,M,C)",(W,M,C),"repaired lower bound",Fraction(W+2*C,M+C),flush=True)
            if k==2:
                print("Two-hit witness F, positive weights:",F,weights,flush=True)
            left.remove(k)
            break
    S.delete()
    if not left:
        break
print("Rim-hit strata without a verified lift:",sorted(left))
```
