```python
from itertools import product, permutations
from fractions import Fraction as F
from collections import defaultdict
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack
import sympy as sy

# Four ports per vertex requires doubling a perfect matching of K4.
E = [(0,1),(0,1),(2,3),(2,3),(0,2),(0,3),(1,2),(1,3)]
S = nx.Graph()
inc = [dict() for _ in range(4)]
for e,(u,v) in enumerate(E):
    if e in (1,3):
        z = 4 + (e == 3)
        S.add_edges_from([(u,z),(z,v)])
        inc[u][z] = inc[v][z] = e
    else:
        S.add_edge(u,v)
        inc[u][v] = inc[v][u] = e
ok,emb = nx.check_planarity(S)
assert ok
rot = [tuple(inc[v][z] for z in emb.neighbors_cw_order(v)) for v in range(4)]
print("Scaffold edges and rotations:", E, rot)

def orders(t):
    return {tuple(t[(i+s*j)%4] for j in range(4)) for i in range(4) for s in (-1,1)}

parents = []
C = nx.Graph((v,v^d) for v in range(8) for d in (1,2,4))
parents.append(("cube",C,[(0,1)]))
for L in (8,12,16):
    G = nx.Graph()
    for i in range(L):
        G.add_edges_from([(i,(i+1)%L),(i,L+i),(L+i,L+(i+2)%L)])
    # Rotation covers every edge within each of these three types.
    parents.append((str(L),G,[(0,1),(0,L),(L,L+2)]))

patches = []
for name,G,edges in parents:
    ok,B = nx.check_planarity(G)
    assert ok and max(dict(G.degree()).values()) == 3 and not any(nx.triangles(G).values())
    for u,v in edges:
        def after(x,y):
            ns = list(B.neighbors_cw_order(x))
            j = ns.index(y)
            return (ns[(j+1)%3],ns[(j+2)%3])
        ports = after(u,v) + after(v,u)
        H = G.copy()
        H.remove_nodes_from([u,v])
        assert set(ports) == {x for x in H if H.degree(x)==2} and len(set(ports))==4
        for p in patches:
            if len(p["H"]) != len(H):
                continue
            iso = next(nx.isomorphism.GraphMatcher(H,p["H"]).isomorphisms_iter(),None)
            if iso is not None:
                p["orders"].update(orders(tuple(iso[x] for x in ports)))
                break
        else:
            patches.append(dict(name=f"{name}-{u}:{v}",H=H,P=ports,orders=orders(ports)))

states = []
state_id = {}
for i,p in enumerate(patches):
    H = p["H"]
    aut = list(nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
    canon = {t:min(tuple(a[x] for x in t) for a in aut) for t in p["orders"]}
    for t in sorted(set(canon.values())):
        j = len(states)
        states.append((i,t))
        for s,c in canon.items():
            if c==t:
                state_id[i,s] = j
    print("Patch",p["name"],"facial ports",p["P"],"oriented states",len(set(canon.values())))

edge_ids = defaultdict(list)
for e,uv in enumerate(E):
    edge_ids[uv].append(e)
actions = []
for f in permutations(range(4)):
    dest = {uv:tuple(sorted(f[v] for v in uv)) for uv in edge_ids}
    if any(len(edge_ids[uv])!=len(edge_ids.get(d,())) for uv,d in dest.items()):
        continue
    for images in product(*(permutations(edge_ids[dest[uv]]) for uv in edge_ids)):
        g = {a:b for uv,bs in zip(edge_ids,images) for a,b in zip(edge_ids[uv],bs)}
        h = [[rot[f[v]].index(g[e]) for e in rot[v]] for v in range(4)]
        if not any(all((t[(k+1)%4]-t[k])%4==sign for t in h for k in range(4))
                   for sign in (1,3)):
            continue
        maps = []
        for v in range(4):
            inv = [h[v].index(k) for k in range(4)]
            maps.append(np.array([state_id[i,tuple(t[k] for k in inv)] for i,t in states]))
        actions.append((f,maps))

T = len(states)
nrep = fixed = 0
for start in range(0,T**4,65536):
    nums = np.arange(start,min(start+65536,T**4),dtype=np.int64)
    digs = [(nums//(T**(3-v)))%T for v in range(4)]
    keep = np.ones(len(nums),dtype=bool)
    for f,maps in actions:
        image = sum(maps[v][digs[v]]*T**(3-f[v]) for v in range(4))
        keep &= nums<=image
        fixed += int(np.count_nonzero(nums==image))
    nrep += int(keep.sum())
assert fixed == len(actions)*nrep
print("Raw layouts, plane scaffold symmetries, orbit representatives:",T**4,len(actions),nrep,flush=True)

# A random orientation makes only its head available on each external edge.
# Local independent sets may use any subset of the available ports. This
# induces compatible mask quadruples even when different patches use
# different conditional laws. A common availability law can certify every
# orbit at once; its failure is NOT an infeasibility certificate.
def avail(d,v):
    return sum(1<<j for j,e in enumerate(rot[v]) if E[e][(d>>e)&1]==v)

def oriented_law(prob):
    ds = [d for d in range(256) if all(prob[avail(d,v)] for v in range(4))]
    A = np.array([[int(avail(d,v)==m) for d in ds] for v in range(4) for m in range(16)])
    b = list(prob)*4
    r = linprog(np.zeros(len(ds)),A_eq=A,b_eq=list(map(float,b)),method="highs-ds")
    if not r.success:
        print("No certified scaffold law for this template:",r.message)
        return None
    x = [F(float(z)).limit_denominator(10**6) for z in r.x]
    assert all(z>=0 for z in x) and sum(x)==1
    assert all(sum(x[j] for j in np.flatnonzero(row))==t for row,t in zip(A,b))
    return [(d,z) for d,z in zip(ds,x) if z]

def solve_patch(p,prob):
    H,ports = p["H"],p["P"]
    V = sorted(H)
    masks = [m for m in range(16) if prob[m]]
    rows,groups = [],[]
    comp = nx.complement(H)
    for g,m in enumerate(masks):
        allowed = set(V)-{x for j,x in enumerate(ports) if not (m>>j)&1}
        # Maximal within the available graph suffices for lower demands.
        for I in nx.find_cliques(comp.subgraph(allowed)):
            rows.append(sum(1<<v for v in I))
            groups.append(g)
    R = np.array(rows,dtype=np.int64)
    N = len(R)
    Vmat = np.array([(R>>v)&1 for v in V],dtype=np.int8)
    groups = np.array(groups)
    Gmat = csr_matrix((np.ones(N),(groups,np.arange(N))),shape=(len(masks),N))
    r = linprog(np.r_[np.zeros(N),-1.0],
                A_ub=hstack([-csr_matrix(Vmat),np.ones((len(V),1))]),b_ub=np.zeros(len(V)),
                A_eq=hstack([Gmat,csr_matrix((len(masks),1))]),
                b_eq=[float(prob[m]) for m in masks],method="highs-ds")
    assert r.success,r.message
    idx = np.flatnonzero(r.x[:-1]>1e-10)
    q = F(float(r.x[-1])).limit_denominator(10**6)
    x = [F(float(r.x[j])).limit_denominator(10**6) for j in idx]
    def check():
        return (all(z>=0 for z in x)
                and all(sum(z for j,z in zip(idx,x) if groups[j]==g)==prob[m]
                        for g,m in enumerate(masks))
                and all(sum(z for j,z in zip(idx,x) if (rows[j]>>v)&1)>=q for v in V))
    if not check():
        eq = [[int(groups[j]==g) for j in idx]+[0] for g in range(len(masks))]
        rhs = [prob[m] for m in masks]
        for k in range(len(V)):
            if abs(r.ineqlin.residual[k])<1e-8:
                eq.append([int(Vmat[k,j]) for j in idx]+[-1])
                rhs.append(F(0))
        sol,params = sy.Matrix(eq).gauss_jordan_solve(sy.Matrix(rhs))
        assert not len(params)
        *x,q = map(F,sol)
    assert check()
    for j in idx:
        I = {v for v in V if (rows[j]>>v)&1}
        assert not H.subgraph(I).number_of_edges()
        assert all(v not in I or (masks[groups[j]]>>k)&1 for k,v in enumerate(ports))
    # Independent upper certificate for the fixed availability subproblem.
    w = [F(max(0.0,float(-z))).limit_denominator(10**6) for z in r.ineqlin.marginals]
    D = lcm(*(z.denominator for z in w))
    w = [int(D*z) for z in w]
    W = np.array(w,dtype=np.int64 if sum(w)<2**62 else object) @ Vmat
    upper = sum(prob[m]*int(max(W[groups==g])) for g,m in enumerate(masks))/sum(w)
    assert q<=upper
    return q,upper,[(masks[groups[j]],rows[j],z) for j,z in zip(idx,x)]

for label,prob in [
    ("balanced", [F(1,6) if m.bit_count()==2 else F(0) for m in range(16)]),
    ("independent", [F(1,16)]*16)
]:
    orient = oriented_law(prob)
    if orient is None:
        continue
    print("Template",label,"scaffold support",[(d,str(z)) for d,z in orient],flush=True)
    tested = []
    for p in patches:
        lo,hi,cert = solve_patch(p,prob)
        tested.append(lo)
        print(p["name"],"certified interval",str(lo),str(hi),"positive local rows",len(cert),flush=True)
    if min(tested)>=F(3,8):
        print("ALL ORBITS CERTIFIED:",nrep,"common guaranteed marginal",str(min(tested)))
        break
else:
    print("No single template tried certified all layouts; layout-dependent mask LPs remain open.")
```
