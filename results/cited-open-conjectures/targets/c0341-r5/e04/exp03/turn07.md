```python
from collections import Counter
from itertools import combinations, product
from operator import itemgetter
from fractions import Fraction as Q
from math import lcm
from time import monotonic
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Glucose3

# Can ANY four-face deletion on the three previously screened cores amplify?
# A four-face cannot be shortened by two on any one of its paths: the
# other paths have positive length and the underlying cycle has >=3 edges.
# Thus testing all parity-minimal vectors also covers arbitrary lengths.
start = monotonic()
prism = nx.Graph([(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,5),(4,5)])

def bank(core):
    edges = sorted(tuple(sorted(e)) for e in core.edges())
    m = len(edges)
    ix = {e:i for i,e in enumerate(edges)}
    def ei(u,v):
        return ix[tuple(sorted((u,v)))]
    cycles = set()
    for i,(u,v) in enumerate(edges):
        h = core.copy()
        h.remove_edge(u,v)
        for p in nx.all_simple_paths(h,u,v):
            cycles.add(tuple(sorted([i]+[ei(a,b) for a,b in zip(p,p[1:])])))
    cycles = sorted(cycles,key=lambda c:(len(c),c))
    autos = [itemgetter(*(ei(p[u],p[v]) for u,v in edges)) for p in
             nx.algorithms.isomorphism.GraphMatcher(core,core).isomorphisms_iter()]
    minimal = set()
    for base in product((1,2),repeat=m):
        if any(f(base)<base for f in autos):
            continue
        stab = [f for f in autos if f(base)==base]
        cs,ds = [],[]
        for c in cycles:
            L = sum(base[i] for i in c)
            if L%2 and L<9:
                cs.append(c)
                ds.append((9-L)//2)
        inc = [sum(1<<j for j,c in enumerate(cs) if i in c) for i in range(m)]
        a = list(base)
        def visit(t,b1,b2,b3,locked):
            active = t|b1|b2|b3
            if any(a[i]>base[i] and not inc[i]&active for i in range(m)):
                return
            need = b3 or b2 or b1
            if not need:
                minimal.add(min(f(a) for f in stab))
                return
            c = cs[(need & -need).bit_length()-1]
            for i in c:
                bit = 1<<i
                if locked & bit:
                    continue
                z = inc[i]
                a[i] += 2
                visit((t & ~z)|(b1 & z), (b1 & ~z)|(b2 & z),
                      (b2 & ~z)|(b3 & z), b3 & ~z, locked)
                a[i] -= 2
                locked |= bit
        visit(0,*(sum(1<<j for j,d in enumerate(ds) if d==r) for r in (1,2,3)),0)
    emb = nx.check_planarity(core)[1]
    seen = set()
    faces = []
    for u in emb:
        for v in emb[u]:
            if (u,v) not in seen:
                f = emb.traverse_face(u,v,seen)
                faces.append(tuple(ei(i,j) for i,j in zip(f,f[1:]+f[:1])))
    return edges,faces,sorted(minimal)

def expand(n,edges,a,marked):
    es,idx = [],[]
    for i,((u,v),L) in enumerate(zip(edges,a)):
        p = [u,*range(n,n+L-1),v]
        n += L-1
        if i in marked:
            idx.extend(range(len(es),len(es)+L))
        es.extend(zip(p,p[1:]))
    return n,es,idx

var = lambda v,c: 7*v+c+1
def fix(v,mask):
    return [var(v,c) if mask>>c&1 else -var(v,c) for c in range(7)]
vertex_clauses = {}
def cardinality(n):
    if n not in vertex_clauses:
        vertex_clauses[n] = [[-var(v,c) for c in cs] for v in range(n)
                             for cs in combinations(range(7),4)] + [
                             [var(v,c) for c in cs] for v in range(n)
                             for cs in combinations(range(7),5)]
    return vertex_clauses[n]

def integral(n,es,idx):
    # A selector disables just the queried edge. A single intact model
    # witnesses overlap zero simultaneously for all the candidate deletions.
    sel = {e:7*n+j+1 for j,e in enumerate(idx)}
    clauses = cardinality(n) + [[-var(u,c),-var(v,c)]+([-sel[e]] if e in sel else [])
                                for e,(u,v) in enumerate(es) for c in range(7)]
    clauses.extend([s,t] for s,t in combinations(sel.values(),2))
    misses = []
    with Glucose3(bootstrap_with=clauses) as sl:
        def check(off):
            pos = set(sl.get_model())
            ms = [sum(1<<c for c in range(7) if var(i,c) in pos) for i in range(n)]
            assert all(x.bit_count()==3 for x in ms)
            assert all((ms[u]&ms[v]).bit_count()==int(e==off) for e,(u,v) in enumerate(es))
        u,v = es[idx[0]]
        assert sl.solve(assumptions=list(sel.values())+fix(u,7)+fix(v,56))
        check(-1)
        for e in idx:
            u,v = es[e]
            if sl.solve(assumptions=[-sel[e]]+fix(u,7)+fix(v,25)):
                check(e)
            else:
                misses.append(e)
    return misses

def integerize(xs):
    xs = [Q(float(x)).limit_denominator(10**6) for x in xs]
    d = lcm(*(x.denominator for x in xs))
    return d,np.array([int(d*x) for x in xs],dtype=object)

def fractional(n,es,e):
    # Maximal independent extensions at fixed terminal membership suffice:
    # surplus nonterminal marginal can always be trimmed without changing joint mass.
    u,v = es[e]
    h = nx.empty_graph(n)
    h.add_edges_from(x for j,x in enumerate(es) if j!=e)
    hc = nx.complement(h)
    other = sorted(set(h)-{u,v})
    masks = []
    for s,t in product(range(2),repeat=2):
        vs = set(other)
        if s: vs -= set(h[u])
        if t: vs -= set(h[v])
        for I in nx.find_cliques(hc.subgraph(vs)) if vs else [[]]:
            masks.append((s<<u)+(t<<v)+sum(1<<j for j in I))
    M = np.array([[(z>>i)&1 for z in masks] for i in range(n)],dtype=np.int8)
    J = M[u]*M[v]
    E = np.vstack([np.ones(len(J),np.int8),M[u],M[v]])
    b = np.array([7,3,3])
    r = linprog(-J,A_eq=E,b_eq=b,A_ub=-M[other],b_ub=[-3]*len(other),
                bounds=(0,None),method="highs-ds")
    assert r.success
    idx = np.flatnonzero(r.x>1e-10)
    p,x = integerize(r.x[idx])
    assert min(x)>=0 and np.all(E[:,idx]@x==p*b) and np.all(M[other][:,idx]@x>=3*p)
    beta = Q(int(J[idx]@x),p)
    q,y = integerize([*(-r.eqlin.marginals),*r.ineqlin.marginals])
    y0,yu,yv = y[:3]
    assert all(z<=0 for z in y[3:])
    assert np.all(y[:3]@E+y[3:]@M[other]>=q*J.astype(object))
    assert 7*y0+3*sum(y[1:])==q*beta
    if beta==1:
        return beta,None
    assert 0<=beta<1
    d = int(1/(1-beta))+1
    # At integer scale q, give seed vertices q and subtract the local dual
    # vertex coefficients once per gadget, then replace negative weights by zero.
    wu,wp = max(0,q-yu),max(0,q-yv)
    wi = np.array([max(0,-z) for z in y[3:]],dtype=object)
    z = wi @ M[other]
    F = {(s,t):int(max(z[(M[u]==s)&(M[v]==t)])) for s,t in product(range(2),repeat=2)}
    W = int((3*d+2)*q+d*(wu+wp+sum(wi)))
    T = {(s,t):s*wu+t*q+int(not(s or t))*q for s,t in product(range(2),repeat=2)}
    for _ in range(d-1):
        U = {}
        for (s,t),score in T.items():
            for p1,h1,x1,s1,t1 in product(range(2),repeat=5):
                if p1*h1 or h1*x1 or ((x1 or t) and (s1 or t1)):
                    continue
                value = score+F[s,p1]+wp*p1+q*(h1+x1+t1)+wu*s1
                U[s1,t1] = max(U.get((s1,t1),-1),value)
        T = U
    A = max(score+F[s,p1]+wp*p1+q*(h1+h2+h3) for (s,t),score in T.items()
            for p1,h1,h2,h3 in product(range(2),repeat=4)
            if not(p1*h1 or h1*h2 or h2*h3 or h3*t))
    assert 3*W>7*A
    cert = (d,q,wu,wp,list(zip(other,wi.tolist())),F,W,A,3*W-7*A)
    return beta,cert

found = False
for name,core,total in [("prism",prism,2098),("cube",nx.cubical_graph(),9043),
                        ("octahedron",nx.octahedral_graph(),29964)]:
    edges,faces,vectors = bank(core)
    assert len(vectors)==total
    eligible = [(a,{i for f in faces if sum(a[j] for j in f)==4 for i in f})
                for a in vectors]
    eligible = [(a,mark) for a,mark in eligible if mark]
    print(name,"minimal",total,"with four-face",len(eligible),flush=True)
    tested = misses = done = 0
    for a,mark in eligible:
        n,es,idx = expand(len(core),edges,a,mark)
        bad = integral(n,es,idx)
        tested += len(idx)
        done += 1
        for e in bad:
            misses += 1
            beta,cert = fractional(n,es,e)
            if cert is not None:
                print("DEFICIT",name,edges,a,"deleted edge",es[e],"beta",str(beta),
                      "(d,scale,seed start weight,first internal weight,interior weights,"
                      "conditional interior optima,W,A,margin)",cert,flush=True)
                found = True
                break
        if found or monotonic()-start>273:
            break
    print(name,"completed vectors",done,"individual deletions",tested,
          "needed rational fallback",misses,"elapsed",round(monotonic()-start,1),flush=True)
    if found or done!=len(eligible):
        break
print("mixed joins of the 856 non-C7 subdivisions:",
      (1398+15701+173784)*(377+4507+54463))
```
