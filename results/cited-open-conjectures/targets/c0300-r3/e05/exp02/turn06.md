```python
from itertools import combinations
from collections import Counter
from fractions import Fraction
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

G = nx.from_graph6_bytes(b"OqMB?KO?G@?A?B?@?AO?B")
n = len(G)
E = sorted(tuple(sorted(e)) for e in G.edges())
autos = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
remaining = {d for d in combinations(E,3) if len(set(sum(d,()))) == 6}

def matchings(t):
    if not t:
        yield ()
    for i in range(1,len(t)):
        for m in matchings(t[1:i]+t[i+1:]):
            yield ((t[0],t[i]),)+m

def lift(xs,limit):
    qs = [Fraction(float(x)).limit_denominator(limit) for x in xs]
    D = lcm(*(x.denominator for x in qs))
    return D,[x.numerator*(D//x.denominator) for x in qs]

def classify(d,mult):
    H = G.copy()
    H.remove_edges_from(d)
    terms = tuple(sorted(sum(d,())))
    configs = []
    for m in matchings(terms):
        K = H.copy()
        K.add_edges_from(m)
        if nx.check_planarity(K)[0]:
            for j in range(3):
                short = m[:j]+m[j+1:]
                if not any(H.has_edge(*e) for e in short):
                    configs.append(tuple((2,e) for e in short)+((3,m[j]),))
    rows = sorted(set(r for c in configs for r in c))
    masks = [0]
    for v in range(n):
        ban = sum(1<<u for u in H[v])
        masks += [s|(1<<v) for s in masks if not s&ban]
    S = np.array(masks,dtype=np.int64)
    A = np.array([np.ones(len(S))]+[(S>>v)&1 for v in range(n)],dtype=np.int8)
    Eeq = np.c_[A,np.zeros(n+1)]
    b = np.array([8]+[3]*n)
    U = np.array([((S>>a)&(S>>z)&1)*(-1 if k==2 else 1)
                  for k,(a,z) in rows],dtype=np.int8)
    Uaug = np.c_[U,np.ones(len(rows))]
    rhs = np.array([-1 if k==2 else 2 for k,e in rows])
    objective = np.r_[np.zeros(len(S)),-1]
    bounds = [(0,None)]*len(S)+[(None,None)]
    cache = {}
    def optimum(rr):
        key = tuple(sorted(rr))
        if key in cache:
            return cache[key]
        ids = [rows.index(r) for r in key]
        V = U[ids]
        v = rhs[ids]
        res = linprog(objective,A_eq=Eeq,b_eq=b,A_ub=Uaug[ids],b_ub=v,
                      bounds=bounds,method="highs-ds")
        assert res.success,res.message
        J = np.flatnonzero(res.x[:-1]>1e-9)
        for limit in (1000,10000,100000,1000000,10000000):
            D,wh = lift([*(res.x[j] for j in J),res.x[-1]],limit)
            w,h = np.array(wh[:-1],dtype=object),wh[-1]
            if min(w)<=0 or list(A[:,J]@w)!=[int(i)*D for i in b]:
                continue
            if any(t+h>int(i)*D for t,i in zip(V[:,J]@w,v)):
                continue
            F,yz = lift([*res.eqlin.marginals,*res.ineqlin.marginals],limit)
            y = np.array(yz[:len(b)],dtype=object)
            z = np.array(yz[len(b):],dtype=object)
            if max(z)>0 or sum(z)!=-F or max(y@A+z@V)>0 or (y@b+z@v)*D!=-h*F:
                continue
            result = (Fraction(h,8*D), (8*D,[(int(S[j]),int(x)) for j,x in zip(J,w)]),
                      (F,[(i,x) for i,x in enumerate(yz) if x],key))
            cache[key]=result
            return result
        raise ArithmeticError((d,key))
    global_margin = optimum(rows)[0]
    if global_margin>0:
        totals["strict by host certificate"] += mult*len(configs)
        return
    assert global_margin==0
    totals["legal configurations on zero-margin hosts"] += mult*len(configs)
    for c in configs:
        value,primal,dual = optimum(c)
        assert value>=0
        margins[value] += mult
        if value>0:
            totals["strict on zero-margin host"] += mult
            continue
        singles = [optimum((r,))[0] for r in c]
        if min(singles)==0:
            kind = "inherited single-path equality"
            which[tuple(c[i][0] for i,x in enumerate(singles) if x==0)] += mult
        else:
            doubles = [optimum(q)[0] for q in combinations(c,2)]
            kind = "genuine two-path equality" if min(doubles)==0 else "genuine three-path equality"
        totals[kind] += mult
        if kind not in examples:
            examples[kind] = (d,c,[str(x) for x in singles],primal,dual)

totals = Counter()
which = Counter()
margins = Counter()
examples = {}
while remaining:
    d = min(remaining)
    orb = {tuple(sorted(tuple(sorted((f[u],f[v]))) for u,v in d)) for f in autos}
    remaining -= orb
    classify(d,len(orb))
print("labeled counts",dict(totals))
print("actual configuration margin on zero-universal-margin hosts",
      [(str(x),margins[x]) for x in sorted(margins)])
print("lengths of individually forced equalities, counting labeled configurations",dict(which))
for k,v in examples.items():
    print(k,"(deletions, configuration, single margins, primal, dual)",v)
```
