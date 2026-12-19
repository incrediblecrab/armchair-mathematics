```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from math import lcm
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22
from scipy.optimize import linprog

# Enumerate capped graphs, not just Hamiltonian patches. Deleting a marked
# cubic vertex enumerates every eligible connected patch with three ports.
start = monotonic()
p = F(3, 8)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def canon(a):
    n = len(a)
    def refine(cells):
        while True:
            color = [0]*n
            for i,C in enumerate(cells):
                for v in C:
                    color[v] = i
            new = []
            for C in cells:
                if len(C) == 1:
                    new.append(C)
                    continue
                groups = {}
                for v in C:
                    key = tuple(sorted(color[u] for u in nbr[v]))
                    groups.setdefault(key, []).append(v)
                new.extend(groups[k] for k in sorted(groups))
            if len(new) == len(cells):
                return new
            cells = new
    def search(cells):
        cells = refine(cells)
        if len(cells) == n:
            order = [C[0] for C in cells]
            pos = {v:1<<i for i,v in enumerate(order)}
            return tuple(sum(pos[u] for u in nbr[v]) for v in order)
        j = min((i for i,C in enumerate(cells) if len(C)>1),key=lambda i:len(cells[i]))
        C = cells[j]
        return min(search(cells[:j]+[[v],[u for u in C if u!=v]]+cells[j+1:]) for v in C)
    nbr = [tuple(bits(s)) for s in a]
    groups = {}
    for v in range(n):
        groups.setdefault(len(nbr[v]),[]).append(v)
    return search([groups[k] for k in sorted(groups)])

def connected_without(a,x):
    t = ((1<<len(a))-1) ^ (1<<x)
    seen = 0
    front = t & -t
    while front:
        seen |= front
        new = 0
        for v in bits(front):
            new |= a[v]
        front = new & t & ~seen
    return seen == t

def graph(a):
    g = nx.empty_graph(len(a))
    g.add_edges_from((v,u) for v,s in enumerate(a) for u in bits(s) if u>v)
    return g

def extend(classes):
    out = set()
    for a in classes:
        n = len(a)
        avail = [v for v,s in enumerate(a) if s.bit_count()<3]
        leaves = {v for v in avail if a[v].bit_count()==1}
        for d in (1,2,3):
            for P in combinations(avail,d):
                if d>1 and not leaves.issubset(P):
                    continue
                if any(a[u]>>v&1 for u,v in combinations(P,2)):
                    continue
                mask = sum(1<<v for v in P)
                b = tuple(s | ((1<<n) if mask>>v&1 else 0) for v,s in enumerate(a))+(mask,)
                # Prefer a leaf deletion, then a non-cut degree-two deletion.
                # If neither is possible, some non-cut cubic vertex is deletable.
                if d==3 and any(s.bit_count()==2 and connected_without(b,v) for v,s in enumerate(b)):
                    continue
                out.add(canon(b))
    return sorted(a for a in out if nx.check_planarity(graph(a))[0])

def ints(values):
    q = [F(float(x)).limit_denominator(10**7) for x in values]
    d = lcm(*(x.denominator for x in q))
    return d,[int(x*d) for x in q]

def unrestricted(g):
    assert set(g)==set(range(len(g))) and nx.check_planarity(g)[0]
    assert max(dict(g.degree()).values())<=3 and not any(nx.triangles(g).values())
    S = list(nx.find_cliques(nx.complement(g)))
    B = np.zeros((len(g),len(S)),dtype=np.int8)
    for j,s in enumerate(S):
        B[s,j]=1
    r = linprog(np.ones(len(S)),A_ub=-B,b_ub=-np.ones(len(g)),method="highs-ds")
    assert r.success
    js = np.flatnonzero(r.x>0)
    d,a = ints(r.x[js])
    assert min(a)>=0 and min(B[:,js] @ np.array(a,dtype=object))>=d
    _,w = ints(-r.ineqlin.marginals)
    assert min(w)>=0
    nb = [sum(1<<u for u in g[v]) for v in range(len(g))]
    @lru_cache(None)
    def mwis(t):
        if not t:
            return 0
        v = max(bits(t),key=lambda i:(t&nb[i]).bit_count())
        rest = t^(1<<v)
        return max(mwis(rest),w[v]+mwis(rest&~nb[v]))
    A,W = mwis((1<<len(g))-1),sum(w)
    assert F(W,A)==F(sum(a),d)
    print("UNRESTRICTED",sorted(g.edges()),"weights",w,"W,A",W,A,
          "chi_f",str(F(W,A)),"8A-3W",8*A-3*W,flush=True)

def fallback(a,x):
    n = len(a)
    P = a[x]
    S = [0]
    for v in range(n):
        if v!=x:
            S += [s|(1<<v) for s in S if not (a[v]&s)]
    M = np.array([[1]*len(S)]+[[(s>>v)&1 for s in S] for v in range(n) if v!=x]
                 +[[not(s&P) for s in S]],dtype=np.int8)
    c = np.array([(s&P).bit_count()>=2 for s in S],dtype=np.int64)
    r = linprog(c,A_eq=M[:-1],b_eq=[1]+[3/8]*(n-1),
                A_ub=-M[-1:],b_ub=[-3/8],method="highs-ds")
    if r.status==2:
        print("Cap failure",a,x,flush=True)
        unrestricted(graph(a))
        raise SystemExit
    assert r.success,r.message
    js = np.flatnonzero(r.x>0)
    d,nums = ints(r.x[js])
    mass = M[:,js] @ np.array(nums,dtype=object)
    assert min(nums)>=0 and mass[0]==d and all(8*k==3*d for k in mass[1:-1])
    assert 8*mass[-1]>=3*d
    h,b = ints([*r.eqlin.marginals,-r.ineqlin.marginals[0]])
    assert b[-1]>=0 and np.all(M.T @ np.array(b,dtype=object) <= c.astype(object)*h)
    q = F(sum(int(c[j])*k for j,k in zip(js,nums)),d)
    assert q==(F(b[0])+p*sum(b[1:]))/h
    cert = (d,[(S[j],k) for j,k in zip(js,nums)],h,b)
    if q>F(1,2):
        g = graph(a)
        g.remove_node(x)
        double = nx.disjoint_union(g,g)
        idx = {v:i for i,v in enumerate(g)}
        double.add_edges_from((idx[v],n-1+idx[v]) for v in bits(P))
        print("Majority failure",a,x,q,cert,flush=True)
        unrestricted(double)
        raise SystemExit
    return q,cert

six = list(combinations(range(8),6))
def test_roots(a):
    n = len(a)
    var = lambda v,i:8*v+i+1
    # Guards permit reusing the SAT instance at every root. A deleted root
    # is fixed empty; all other vertices must occur in at least three rows.
    guard = lambda v:8*n+1+v
    cnf = [[-var(v,i),-var(u,i)] for v,s in enumerate(a)
           for u in bits(s) if u>v for i in range(8)]
    cnf += [[guard(v)]+[var(v,i) for i in T] for v in range(n) for T in six]
    with Minisat22(bootstrap_with=cnf) as solver:
        for x,s in enumerate(a):
            if s.bit_count()!=3 or not connected_without(a,x):
                continue
            P = tuple(bits(s))
            fixed = dict(zip(P,(7,11,19)))
            fixed[x]=0
            ass = [guard(v) if v==x else -guard(v) for v in range(n)]
            ass += [var(v,i) if m>>i&1 else -var(v,i) for v,m in fixed.items() for i in range(8)]
            solver.conf_budget(1800)
            if solver.solve_limited(assumptions=ass) is True:
                pos = set(k for k in solver.get_model() if k>0)
                rows = [sum(1<<i for i in [i for i in range(8) if var(v,i) in pos][:3])
                        for v in range(n)]
                assert all(m.bit_count()==(0 if v==x else 3) for v,m in enumerate(rows))
                assert all(not(rows[u]&rows[v]) for v,s in enumerate(a) for u in bits(s))
                counts = Counter(sum((rows[v]>>i)&1 for v in P) for i in range(8))
                assert counts=={0:3,1:3,3:2}
                # 2*1[K>=2] >= K-1+1[K=0] gives the matching LP lower bound.
                yield x,F(1,4),"eight",rows
            else:
                q,cert = fallback(a,x)
                yield x,q,"LP",cert

atlas = nx.graph_atlas_g()
worst = F(-1)
known = {11:1915,12:6379,13:21311,14:75345}
for n in range(4,15):
    if n<=7:
        classes = sorted(canon(tuple(sum(1<<u for u in g[v]) for v in range(n)))
                         for g in atlas if len(g)==n and nx.is_connected(g)
                         and max(dict(g.degree()).values())<=3 and not any(nx.triangles(g).values())
                         and nx.check_planarity(g)[0])
    else:
        classes = extend(classes)
    if n in known:
        assert len(classes)==known[n],(n,len(classes),known[n])
    hist,methods = Counter(),Counter()
    for j,a in enumerate(classes):
        if monotonic()-start>245:
            print("PARTIAL cap order",n,"parents processed",j,"of",len(classes),
                  "rooted deletions",{str(k):v for k,v in sorted(hist.items())},flush=True)
            raise SystemExit
        for x,q,method,cert in test_roots(a):
            hist[q]+=1
            methods[method]+=1
            if q>worst:
                worst=q
                print("RECORD cap edges",sorted(graph(a).edges()),"deleted vertex",x,
                      "optimum",str(q),"method",method,"certificate",cert,flush=True)
    print("COMPLETE cap order",n,"parent classes",len(classes),"connected rooted deletions",
          {str(k):v for k,v in sorted(hist.items())},"methods",dict(methods),
          "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>120:
        break
```
