```python
from collections import Counter
from itertools import combinations_with_replacement
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# No symmetry assumption on g: p[v] is the fraction of true vertices
# in orbit v; z[e] is the fraction of edges true at BOTH ends.
# A uniformly sampled edge between two orbits has uniform endpoints
# in their respective orbits (the orbit bipartite graph is biregular).
def marginal_lp(ws, support, radius):
    mult = Counter(ws)
    types = [(w,a) for w in sorted(mult) for a in range(1,w+1)]
    vs = [()]
    for k in range(1, min(len(ws),support,radius)+1):
        for v in combinations_with_replacement(types,k):
            if sum(a for w,a in v) <= radius and not (Counter(w for w,a in v)-mult):
                vs.append(v)
    ids = {v:i for i,v in enumerate(vs)}
    edges = {}
    row, col, val, rhs = [], [], [], []
    def le(terms, b):
        r = len(rhs)
        for c,h in terms:
            row.append(r); col.append(c); val.append(h)
        rhs.append(b)
    bounds = [(0,1)] * len(vs)
    bounds[0] = (0,0)
    for i,v in enumerate(vs):
        if len(v)==1:
            w,a = v[0]
            bounds[i] = (int(w==a),)*2
        nbr = Counter()
        for w, spare in (mult-Counter(w for w,a in v)).items():
            u = tuple(sorted(v+((w,1),)))
            if u in ids: nbr[ids[u]] += spare*w
        for (w,a), m in Counter(v).items():
            rem = list(v); rem.remove((w,a))
            for b,d in ((a-1,a),(a+1,w-a)):
                if d:
                    u = tuple(sorted(rem+([(w,b)] if b else [])))
                    if u in ids: nbr[ids[u]] += m*d
        pos, neg = [(i,sum(nbr.values())-6)], [(i,2)]
        for j,d in nbr.items():
            key = tuple(sorted((i,j)))
            if key not in edges:
                e = edges[key] = len(bounds); bounds.append((0,1))
                le([(e,1),(i,-1)],0); le([(e,1),(j,-1)],0)
            e = edges[key]
            pos.append((e,-d))
            neg.extend(((j,d),(e,-d)))
        le(pos,0)   # true-to-false incidences <= 6*p[i]
        le(neg,2)   # false-to-true incidences <= 2*(1-p[i])
    A = coo_matrix((val,(row,col)),shape=(len(rhs),len(bounds))).tocsr()
    res = linprog([0]*len(bounds), A_ub=A, b_ub=rhs, bounds=bounds,
                  method='highs',options={'time_limit':10})
    return res.status,len(vs)

for w in range(1,7):
    results = {}
    for m in range(3,14):
        result,n = marginal_lp([w]*m, 5, max(w+3,8))
        results[m] = result
        if result == 2:
            break
    print('width',w,'LP statuses (0=feasible, 2=infeasible):',results,
          'last orbit count:',n,flush=True)
```
