```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from random import Random
from time import monotonic

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Minisat22

rng = Random(413004)
begin = monotonic()

def zig(t):
    return [t[k//2] if k % 2 == 0 else t[-1-k//2] for k in range(len(t))]

def expanded(G, w, ell):
    a = [i for i, wi in enumerate(w) for _ in range(wi)]
    n = len(a)
    A = [bytearray(n) for _ in a]
    B = [bytearray(n) for _ in a]
    col = [1]*n
    starts = []
    best = 1
    for i in reversed(range(n)):
        row = 1
        for j in range(i+1, n):
            if not G.has_edge(a[i], a[j]):
                x, y = col[j]+1, row+1
                A[i][j], B[i][j] = x, y
                col[j], row = max(col[j], y), max(row, x)
                best = max(best, x)
                if x >= ell:
                    starts.append((i,j))
    def sample():
        i,j = rng.choice(starts)
        walk = [i,j]
        mode = rng.randrange(3)
        for k in range(2,ell):
            if k % 2 == 0:
                opts = [s for s in range(i+1,j) if B[s][j] >= ell-k+1]
                i = opts[0] if mode==0 else opts[-1] if mode==1 else rng.choice(opts)
                walk.append(i)
            else:
                opts = [s for s in range(j-1,i,-1) if A[i][s] >= ell-k+1]
                j = opts[0] if mode==0 else opts[-1] if mode==1 else rng.choice(opts)
                walk.append(j)
        assert zig(sorted(walk)) == walk
        assert all(not G.has_edge(a[u],a[v]) for u,v in zip(walk,walk[1:]))
        return Counter(a[v] for v in walk)
    return best, sample

def independent_check(G, w):
    a = [i for i, wi in enumerate(w) for _ in range(wi)]
    @lru_cache(None)
    def ext(i,j,left):
        if left:
            return max((1+ext(t,j,False) for t in range(i+1,j)
                        if not G.has_edge(a[t],a[j])), default=0)
        return max((1+ext(i,t,True) for t in range(i+1,j)
                    if not G.has_edge(a[i],a[t])), default=0)
    return (sum(nx.triangles(G).values())//3,
            max(2+ext(i,j,True) for i,j in combinations(range(len(a)),2)
                if not G.has_edge(a[i],a[j])))

def weight_search(G, n, ell, deadline):
    b = len(G)
    cs = list(nx.find_cliques(nx.complement(G)))
    M = np.array([[int(i in c) for i in range(b)] for c in cs])
    lp = linprog(-np.ones(b), A_ub=M, b_ub=np.full(len(cs),ell-1),
                 bounds=(1,7), method='highs')
    if lp.success:
        y = [max(Fraction(),Fraction(float(-x)).limit_denominator(10000))
             for x in lp.ineqlin.marginals]
        resid = [1-sum(y[k] for k,c in enumerate(cs) if i in c) for i in range(b)]
        if (ell-1)*sum(y)+sum(max(d,7*d) for d in resid) < n:
            return 'rational clique exclusion', None

    P = IDPool()
    W = {(i,s):P.id(('w',i,s)) for i in range(b) for s in range(2,8)}
    cnf = [[-W[i,s],W[i,s-1]] for i in range(b) for s in range(3,8)]
    cnf.extend(CardEnc.equals(list(W.values()),n-b,vpool=P,
                              encoding=EncType.totalizer).clauses)
    for c in cs:
        if len(c)>=ell:
            return 'clique exclusion', None
        lits = [W[i,s] for i in c for s in range(2,8)]
        if len(lits)>ell-1-len(c):
            cnf.extend(CardEnc.atmost(lits,ell-1-len(c),vpool=P,
                                      encoding=EncType.totalizer).clauses)

    # D(i,j) lower-bounds the maximum path starting in block i, in [i,j].
    # U(i,j) permits choosing its first block in [i,j), adjacent in blue to j.
    # An outer blue pair can contribute 2h vertices before that path if both
    # blocks have size >=h. The next (left) vertex must be blue-adjacent to j.
    D = lambda i,j,t: P.id(('D',i,j,t))
    U = lambda i,j,t: P.id(('U',i,j,t))
    def lower(i,j,v,prem):
        cnf.append([-x for x in prem]+([D(i,j,v)] if v<ell else []))
    for j in range(b):
        for i in range(j,-1,-1):
            if i==j:
                cnf.append([D(i,i,1)])
                for s in range(2,8):
                    lower(i,i,s,[W[i,s]])
                continue
            blue = not G.has_edge(i,j)
            for t in range(1,ell):
                lower(i,j,t,[D(i,j-1,t)])
                if i+1<j:
                    cnf.append([-U(i+1,j,t),U(i,j,t)])
                if blue:
                    cnf.append([-D(i,j-1,t),U(i,j,t)])
            if not blue:
                continue
            for s in range(1,8):
                ws = [W[i,s]] if s>1 else []
                for v in range(1,8):
                    lower(i,j,s+v,ws+([W[j,v]] if v>1 else []))
                if i+1<j:
                    pre = ws+([W[j,s]] if s>1 else [])
                    for t in range(1,ell-2*s+1):
                        lower(i,j,t+2*s,pre+[U(i+1,j,t)])
                    # U is a threshold predicate, including for lengths
                    # that are prefixes of a longer constructible path.
            for t in range(2,ell):
                cnf.append([-D(i,j,t),D(i,j,t-1)])
    with Minisat22(bootstrap_with=cnf) as S:
        while monotonic()<deadline:
            S.conf_budget(180)
            ans = S.solve_limited()
            if ans is None:
                continue
            if not ans:
                return 'fixed-order SAT exclusion', None
            pos = set(S.get_model())
            w = [1+sum(W[i,h] in pos for h in range(2,8)) for i in range(b)]
            assert sum(w)==n
            m, sample = expanded(G,w,ell)
            if m<ell:
                assert independent_check(G,w)==(0,m)
                return 'COUNTEREXAMPLE',(w,m)
            for _ in range(48):
                c = sample()
                S.add_clause([-W[i,h] for i,h in c.items() if h>1])
    return 'fixed-order unresolved', None

def search(b,n,ell,h,seconds):
    deadline = monotonic()+seconds
    P = IDPool()
    V = range(b)
    pairs = list(combinations(V,2))
    E = {(i,j):P.id(('edge',i,j)) for i,j in pairs}
    def edge(i,j):
        return E[min(i,j),max(i,j)]
    cnf = [[-edge(i,j),-edge(i,k),-edge(j,k)] for i,j,k in combinations(V,3)]
    # Maximality is safe even under the additional unweighted AP restriction.
    for i,j in pairs:
        choices = [edge(i,j)]
        for t in V:
            if t==i or t==j:
                continue
            z=P.id(('common',i,j,t))
            cnf.extend([[-z,edge(i,t)],[-z,edge(j,t)]])
            choices.append(z)
        cnf.append(choices)
    for subset in combinations(V,h):
        path=zig(subset)
        cnf.append([edge(i,j) for i,j in zip(path,path[1:])])

    # The twin quotient is itself maximal triangle-free. With at most five
    # vertices it is bipartite or C5: a nonbipartite triangle-free graph on
    # <=5 vertices must be exactly C5. Both are excluded for all weights by
    # the 2N/5 independent-set cover. Do not restrict the ordering of twins.
    rep=[P.id(('representative',i)) for i in V]
    cnf.extend(CardEnc.atleast(rep,6,vpool=P,encoding=EncType.totalizer).clauses)
    for i,j in pairs:
        witnesses=[-rep[i],-rep[j],edge(i,j)]
        for t in V:
            if t in (i,j):
                continue
            z=P.id(('rows-differ-at',i,j,t))
            cnf.extend([[-z,edge(i,t),edge(j,t)],[-z,-edge(i,t),-edge(j,t)]])
            witnesses.append(z)
        cnf.append(witnesses)

    print('START',b,'unweighted AP forbidden',h,'variables',P.top,
          'clauses',len(cnf),flush=True)
    stats=Counter()
    outcome='budget'
    first=None
    with Minisat22(bootstrap_with=cnf) as S:
        while monotonic()<deadline:
            S.conf_budget(450)
            ans=S.solve_limited()
            if ans is None:
                stats['base interruptions']+=1
                continue
            if not ans:
                outcome='base enumeration exhausted'
                break
            pos=set(S.get_model())
            G=nx.empty_graph(b)
            G.add_edges_from(p for p,v in E.items() if v in pos)
            signature=nx.to_graph6_bytes(G,header=False).decode().strip()
            if first is None:
                first=signature
                assert len({frozenset(G[i]) for i in V})>=6
                assert expanded(G,[1]*b,h)[0]<h
            status,hit=weight_search(G,n,ell,min(deadline,monotonic()+3.0))
            stats[status]+=1
            if hit:
                w,m=hit
                print('COUNTEREXAMPLE',b,n,ell,'ordered sizes',w,
                      'red pairs 1-based',[(i+1,j+1) for i,j in pairs if G.has_edge(i,j)],
                      'independent (triangle count,max blue AP)',(0,m),flush=True)
                return True
            S.add_clause([v for p,v in E.items() if v not in pos])
    print('RESULT',b,n,ell,'unweighted AP forbidden',h,outcome,dict(stats),
          'first non-C5-template graph6',first,flush=True)
    return False

for b,n,ell,h,sec in [(12,48,20,6,54),(17,68,28,8,86),
                       (12,48,20,7,66),(17,68,28,9,65)]:
    if search(b,n,ell,h,min(sec,max(0,279-(monotonic()-begin)))):
        break
```
