```python
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

# In H = P-xy replace each remaining edge independently by a path.
# Lengths 1, 2, 3, >=4 have exact scaled overlap intervals as below.
# Conditional on the original vertex bits, path interiors can be sampled
# separately. Hence these constraints on ONE joint law are exact.
bounds = [(0,0),(1,3),(0,2),(0,3),(1,2)]
start = monotonic()
def edge(u,v):
    return (min(u,v),max(u,v))

def qvec(a):
    return np.array([Q(float(x)).limit_denominator(10**7) for x in a],dtype=object)

def investigate(P, xy):
    n = len(P)
    x,y = xy
    E = sorted(edge(u,v) for u,v in P.edges if edge(u,v)!=xy)
    m = len(E)
    ix = {e:i for i,e in enumerate(E)}
    triangles = [sum(1<<ix[e] for e in combinations(t,2)) for t in combinations(range(n),3)
                 if all(e in ix for e in combinations(t,2))]
    gm = nx.algorithms.isomorphism.GraphMatcher(P,P)
    perms = {tuple(ix[edge(p[a],p[b])] for a,b in E)
             for p in gm.isomorphisms_iter() if edge(p[x],p[y])==xy}
    B = np.vstack([np.ones(1<<n,dtype=int),
                   (np.arange(1<<n)[None,:] >> np.arange(n)[:,None]) & 1])
    C = np.array([B[1+a]*B[1+b] for a,b in E])
    obj = B[1+x]*B[1+y]
    b = [8]+[3]*n
    local2 = [(ix[edge(x,z)],ix[edge(z,y)]) for z in range(n)
              if edge(x,z) in ix and edge(z,y) in ix]
    H0 = P.copy()
    H0.remove_edge(x,y)
    local3 = [tuple(ix[edge(u,v)] for u,v in zip(path,path[1:]))
              for path in nx.all_simple_paths(H0,x,y,cutoff=3) if len(path)==4]

    def expanded(state,extra=0):
        H = nx.empty_graph(n)
        for (u,v),s in zip(E,state):
            assert 0<=s<4
            nx.add_path(H,[u,*range(len(H),len(H)+s),v])
        if extra:
            nx.add_path(H,[x,*range(len(H),len(H)+extra-1),y])
        return H

    def obstruction(state,extra):
        H = expanded(state,extra)
        assert nx.check_planarity(H)[0] and max(dict(H.degree()).values())<=3
        assert not any(nx.triangles(H).values())
        I = list(nx.find_cliques(nx.complement(H)))
        A = np.array([[int(v in S) for v in range(len(H))] for S in I])
        r = linprog(-np.ones(len(H)),A_ub=A,b_ub=np.ones(len(I)),method="highs-ds")
        assert r.success
        z = qvec(r.x)
        D = lcm(*(k.denominator for k in z))
        w = [int(k*D) for k in z]
        alpha = max(sum(w[v] for v in S) for S in I)
        assert min(w)>=0 and 8*alpha<3*sum(w)
        print("STRICT",xy,"added path",extra,"edges",sorted(edge(*e) for e in H.edges),
              "w",w,"w(V)",sum(w),"alpha_w",alpha,"gap",3*sum(w)-8*alpha,flush=True)
        raise SystemExit

    solver = Solver(name='g4')
    color = lambda v,i: 1+8*v+i
    for v in range(n):
        colors = [color(v,i) for i in range(8)]
        for t in combinations(colors,6):
            solver.add_clause(list(t))
        for t in combinations(colors,4):
            solver.add_clause([-i for i in t])
    def fix(v,T):
        return [color(v,i) if i in T else -color(v,i) for i in range(8)]
    for i in fix(x,{0,1,2}):
        solver.add_clause([i])
    tags = []
    nextid = 8*n+1
    for u,v in E:
        zero,positive,unequal = range(nextid,nextid+3)
        common = list(range(nextid+3,nextid+11))
        diff = list(range(nextid+11,nextid+19))
        nextid += 19
        for i in range(8):
            a,c = color(u,i),color(v,i)
            solver.add_clause([-zero,-a,-c])
            solver.add_clause([-common[i],a])
            solver.add_clause([-common[i],c])
            solver.add_clause([-diff[i],a])
            solver.add_clause([-diff[i],-c])
        solver.add_clause([-positive]+common)
        solver.add_clause([-unequal]+diff)
        tags.append([(zero,),(positive,),(unequal,),(),(positive,unequal)])
    yfix = [fix(y,set(range(k))|set(range(3,6-k))) for k in range(4)]
    satcache = {}
    def sat(state,k):
        if (state,k) not in satcache:
            assumptions = [h for j,s in enumerate(state) for h in tags[j][s]]+yfix[k]
            if solver.solve(assumptions=assumptions):
                model = {i for i in solver.get_model() if i>0}
                sets = [sum(1<<i for i in range(8) if color(v,i) in model) for v in range(n)]
                assert all(a.bit_count()==3 for a in sets)
                assert (sets[x]&sets[y]).bit_count()==k
                assert all(bounds[s][0]<=(sets[u]&sets[v]).bit_count()<=bounds[s][1]
                           for (u,v),s in zip(E,state))
                satcache[state,k] = True,()
            else:
                satcache[state,k] = False,tuple(solver.get_core() or ())
        return satcache[state,k]

    lpcount = 0
    ecache = {}
    def exact(state):
        nonlocal lpcount
        if state in ecache:
            return ecache[state]
        lo = int(any(state[i]==state[j]==0 for i,j in local2))
        hi = 2 if (any(state[i]==state[j]==state[h]==0 for i,j,h in local3) or
                   any({state[i],state[j]}=={0,1} for i,j in local2)) else 3
        ans = []
        for sign,k in ((1,lo),(-1,hi)):
            if sat(state,k)[0]:
                ans.append(k)
                continue
            lpcount += 1
            keep = np.ones(1<<n,dtype=bool)
            rows,rhs = [],[]
            for s,row in zip(state,C):
                l,u = bounds[s]
                if u==0:
                    keep &= row==0
                else:
                    if l:
                        rows.append(-row); rhs.append(-l)
                    if u<3:
                        rows.append(row); rhs.append(u)
            A = B[:,keep]
            c = obj[keep]
            U = np.array(rows,dtype=int).reshape(-1,1<<n)[:,keep]
            r = linprog(sign*c,A_eq=A,b_eq=b,A_ub=U if rows else None,
                        b_ub=rhs if rows else None,method='highs-ds')
            if r.status==2:
                obstruction(state,0)
            assert r.success,r.message
            J = np.flatnonzero(r.x>0)
            p,dual,z = map(qvec,(r.x[J],r.eqlin.marginals,r.ineqlin.marginals))
            val = c[J]@p
            assert min(p)>=0 and all(A[:,J]@p==b)
            assert all(U[:,J]@p<=rhs) and all(z<=0)
            assert all(dual@A+z@U<=sign*c) and sign*val==dual@b+sum(a*h for a,h in zip(z,rhs))
            ans.append(val)
        l,u = ans
        if l>2 or u<1:
            obstruction(state,3 if l>2 else 2)
        ecache[state] = l,u
        return l,u

    hist,examples = Counter(),{}
    def box(state,unknown,mult):
        # Unfixed nonedges allow lengths 2,3,>=4. Their union has no
        # constraint; their intersection requires an overlap in [1,2].
        lo,hi = exact(state)
        branch = None
        if unknown:
            hard = tuple(4 if i in unknown else s for i,s in enumerate(state))
            for k in {lo,hi}:
                if int(k)!=k:
                    branch = min(unknown)
                    break
                ok,core = sat(hard,int(k))
                if not ok:
                    branch = next((i for i in sorted(unknown) if set(tags[i][4]).intersection(core)),
                                  min(unknown))
                    break
        if branch is None:
            hist[lo,hi] += mult*3**len(unknown)
            examples.setdefault((lo,hi),state)
            return
        i = branch
        for s in (1,2,3):
            box(state[:i]+(s,)+state[i+1:],unknown-{i},mult)

    seen = set()
    for real in range(1<<m):
        if real in seen or any(t&real==t for t in triangles):
            continue
        indices = [i for i in range(m) if real>>i&1]
        orbit = {sum(1<<p[i] for i in indices) for p in perms}
        seen.update(orbit)
        S = tuple(0 if real>>i&1 else 3 for i in range(m))
        box(S,{i for i in range(m) if S[i]==3},len(orbit))
    total = sum(3**(m-real.bit_count()) for real in range(1<<m)
                if not any(t&real==t for t in triangles))
    assert sum(hist.values())==total
    solver.delete()
    print("P order",n,"xy",xy,"subdivision patterns",total,
          "exact (8L,8U):count",sorted((str(l),str(u),cnt) for (l,u),cnt in hist.items()),
          "LP endpoint fallbacks",lpcount,"elapsed",round(monotonic()-start,1),flush=True)
    for k,S in examples.items():
        if k not in {(0,2),(0,3),(1,2),(1,3),(2,3)}:
            print("new interval",tuple(map(str,k)),"edges and path lengths",
                  [(e,s+1) for e,s in zip(E,S)],"terminals",xy,flush=True)

prism = nx.circular_ladder_graph(3)
trunc = prism.copy()
a,b,c = sorted(trunc[0])
trunc.remove_node(0)
trunc.add_edges_from([(0,6),(6,7),(7,0),(0,a),(6,b),(7,c)])
for name,P in [('K4',nx.complete_graph(4)),('triangular prism',prism),
               ('cube',nx.cubical_graph()),('vertex-truncated triangular prism',trunc)]:
    gm = nx.algorithms.isomorphism.GraphMatcher(P,P)
    aut = list(gm.isomorphisms_iter())
    rest = {edge(*e) for e in P.edges}
    while rest:
        xy = min(rest)
        rest -= {edge(p[xy[0]],p[xy[1]]) for p in aut}
        print("skeleton",name,"edge",xy,flush=True)
        investigate(P,xy)
        if monotonic()-start>235:
            raise SystemExit
```
