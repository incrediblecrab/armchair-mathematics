```python
from math import comb
from fractions import Fraction
from functools import cache
from collections import Counter
import networkx as nx

@cache
def katona(d, t):
    if d < t:
        return 0
    m = d - (d - t) % 2
    return (1 << (d-m)) * sum(comb(m, i) for i in range((m+t)//2, m+1))

@cache
def benchmark(n, p, q):
    sizes = {d: katona(d, p)*katona(n-d, q) for d in range(p, n-q+1)}
    best = max(sizes.values())
    return best, [d for d in sizes if sizes[d] == best]

def bins(d, cap):
    return [(v, sum(comb(d, i) for i in range(v, d+1)) if v == cap else comb(d, v))
            for v in range(min(d, cap)+1)]

def test(p, q, a, k, b, detailed=False):
    n = a+k+b+1
    cx, cy = (a+k+p+1)//2, (b+k+q+1)//2
    W = [{}, {}]
    for x, wx in bins(a, cx):
        for y, wy in bins(b, cy):
            for j in range(k+1):
                u = (x,j,y)
                weight = wx*comb(k,j)*wy
                if 2*(x+j) >= a+k+p and 2*y >= b+q-1:
                    W[0][u] = weight
                if 2*x >= a+p-1 and 2*(y+k-j) >= b+k+q:
                    W[1][u] = weight
    types = W[0].keys() | W[1].keys()
    # Beyond a cap, that block alone guarantees the relevant bound, and
    # contributes zero to the worst case for the other bound.
    assert cx >= a or all(cx+x >= a+p for x,j,y in types)
    assert cy >= b or all(cy+y >= b+q for x,j,y in types)

    def minima(u, v, s, t):
        x,j,y = u
        X,J,Y = v
        I = s*t + max(0,x+X-a) + max(0,j+J-k) + max(0,b-y-Y)
        O = (1-s)*(1-t) + max(0,a-x-X) + max(0,k-j-J) + max(0,y+Y-b)
        return I,O

    total = sum(map(sum, (W[0].values(), W[1].values())))
    G = nx.DiGraph()
    G.add_nodes_from(['s','t'])
    for u,w in W[0].items():
        G.add_edge('s',(0,u),capacity=w)
    for v,w in W[1].items():
        G.add_edge((1,v),'t',capacity=w)
    edges = []
    for u in W[0]:
        for v in W[1]:
            i,o = minima(u,v,0,1)
            if i < p or o < q:
                edges.append((u,v))
                G.add_edge((0,u),(1,v),capacity=total+1)

    R = nx.algorithms.flow.preflow_push(G,'s','t')
    flow = R.graph['flow_value']
    reach = {'s'}
    stack = ['s']
    while stack:
        u = stack.pop()
        for v,e in R[u].items():
            if v not in reach and e['capacity'] > e['flow']:
                reach.add(v)
                stack.append(v)
    keep = [{u for u in W[s] if ((s,u) in reach) == (s == 0)} for s in (0,1)]
    size = sum(W[s][u] for s in (0,1) for u in keep[s])
    assert 't' not in reach and total-size == flow
    assert all(u not in keep[0] or v not in keep[1] for u,v in edges)

    # Independently certify the lower bound on every deletion cover.
    loads = [Counter(),Counter()]
    for u,v in edges:
        f = R[(0,u)][(1,v)]['flow']
        assert isinstance(f,int) and f >= 0
        loads[0][u] += f
        loads[1][v] += f
    for s in (0,1):
        assert sum(loads[s].values()) == flow
        assert all(loads[s][u] <= W[s][u] for u in W[s])

    best, splits = benchmark(n,p,q)
    if detailed or size > best:
        attained = [min(minima(u,v,s,t)[i]
                        for s in (0,1) for t in (0,1)
                        for u in keep[s] for v in keep[t]) for i in (0,1)]
        assert attained[0] >= p and attained[1] >= q
        print("params(p,q,a,k,b)", (p,q,a,k,b), "n", n,
              "profile_counts", list(map(len,W)), "edges", len(edges))
        print("pool_sizes", [sum(d.values()) for d in W], "cut", flow,
              "cut_needed_strictly_below", total-best)
        print("retained_size", size, "best_product_size", best,
              "optimal_first_block_sizes", splits, "gap", size-best,
              "retained_pair_minima", attained)
        for s in (0,1):
            print("deleted capped (x,j,y), z =", s, sorted(W[s].keys()-keep[s]))
    return size-best, Fraction(size,best)

target = (2,2,31,3,31)
test(*target, detailed=True)
cases = {target}
for p in (2,3,5,8):
    for a in (p+3,p+9,p+29,p+59):
        for k in (1,2,3,5,7):
            cases.add((p,p,a,k,a))
for p,q,a,b in [(2,3,21,32),(2,5,19,48),(3,7,26,55),(2,2,21,41)]:
    for da in (-2,0,2):
        for k in (1,3,5,7):
            cases.add((p,q,a+da,k,b))
results = {}
for args in sorted(cases):
    gap, ratio = test(*args)
    results[args] = (gap, ratio)
    if gap > 0:
        break
print("wins/ties/losses", [sum((g>0)-(g<0)==s for g,r in results.values())
                           for s in (1,0,-1)])
print("p=q=2, a=b=31: (k, size minus best product)")
print([(k,results[2,2,31,k,31][0]) for k in (1,2,3,5,7) if (2,2,31,k,31) in results])
losses = [(r,args,g) for args,(g,r) in results.items() if g < 0]
if losses:
    print("closest strict loss (size/product,params,gap)",max(losses))
```
