```python
from itertools import product, permutations, combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

R = (1,1,2,3)
orders = [(0,)+s for s in permutations(range(1,5)) if s[0]<s[-1]]
layouts = list(product(range(12), repeat=3))

def arm(layout):
    g = nx.Graph()
    for b,k in enumerate(layout):
        nx.add_cycle(g,[5*b+j for j in orders[k]])
    g.add_edges_from([(0,5),(1,6),(2,10),(3,11),(7,12),(8,13),(9,14)])
    assert nx.is_connected(g) and all(d==3-(v==4) for v,d in g.degree())
    return g

def var(v,c):
    return 4*v+c+1

def cnf(g):
    assert set(g)==set(range(len(g)))
    cl = []
    for v in range(len(g)):
        cl.append([var(v,c) for c in range(4)])
        cl.extend([-var(v,c),-var(v,e)] for c,e in combinations(range(4),2))
        for w,d in nx.single_source_shortest_path_length(g,v,cutoff=3).items():
            if w>v:
                cl.extend([-var(v,c),-var(w,c)] for c,r in enumerate(R) if d<=r)
    return cl

profiles = [p for p in product(*(range(r+1) for r in R)) if p.count(0)==1]
def table(g):
    cl = cnf(g)
    ds = nx.single_source_shortest_path_length(g,4)
    y = {}
    for c,r in enumerate(R):
        for k in range(r):
            y[c,k] = 4*len(g)+1+len(y)
            cl.append([-y[c,k]]+[var(v,c) for v in g if ds[v]==k])
    ans = []
    with Solver(name='g3', bootstrap_with=cl) as s:
        for p in profiles:
            ass = [-var(v,c) for v in g for c,k in enumerate(p) if ds[v]<k]
            ass.extend(y[c,k] for c,k in enumerate(p) if k<R[c])
            if s.solve(assumptions=ass):
                ans.append(p)
    return tuple(ans)

tabs,rep,mult,lookup = [],[],Counter(),{}
for layout in layouts:
    t = table(arm(layout))
    if t not in lookup:
        lookup[t] = len(tabs)
        tabs.append(t)
        rep.append(layout)
    mult[lookup[t]] += 1
print('cyclic port orders', [''.join(map(str,row)) for row in orders])
for k,t in enumerate(tabs):
    print('table',k,'count',mult[k],'rep',rep[k],
          'profiles',' '.join(''.join(map(str,p)) for p in t))

def hd(i,j):
    return min((i-j)%5,(j-i)%5)
hub = [h for h in product(range(4),repeat=5)
       if all(h[i]!=h[j] or hd(i,j)>R[h[i]] for i,j in combinations(range(5),2))]
assert len(hub)==80
ALL = (1<<80)-1
def signature(t,i):
    o = f = 0
    for z,h in enumerate(hub):
        choices = [p for p in t if all(p[c]+1+hd(i,j)>R[c] for j,c in enumerate(h))]
        if choices:
            o |= 1<<z
            if all(p[3]==0 for p in choices):
                f |= 1<<z
    return o,f
sigs = [[signature(t,i) for t in tabs] for i in range(5)]

# State retains surviving hub labellings and which of them force a B
# at the first and most recent roots; the last step closes the cycle.
dp = {(ALL,0,0):(1,1,())}
for i in range(5):
    nxt = {}
    for (m,first,prev),(nt,nl,example) in dp.items():
        for k,(o,f) in enumerate(sigs[i]):
            n = m & o & ~(prev & f)
            if i==4:
                n &= ~(first & f)
            key = (n,(f if i==0 else first)&n,f&n) if i<4 else (n,0,0)
            a,b,e = nxt.get(key,(0,0,None))
            nxt[key] = (a+nt,b+nl*mult[k],example+(k,) if e is None else e)
    dp = nxt
    print('prefix length',i+1,'distinct states',len(dp))
dt,dl = Counter(),Counter()
common,union = ALL,0
for (m,_,_),(nt,nl,_) in dp.items():
    dt[m.bit_count()] += nt
    dl[m.bit_count()] += nl
    common &= m
    union |= m
assert sum(dt.values())==len(tabs)**5 and sum(dl.values())==1728**5
print('survivors -> ordered table quintuples',sorted(dt.items()))
print('survivors -> ordered layout quintuples',sorted(dl.items()))
print('common hub labellings',common.bit_count(),'union',union.bit_count(),
      'common by (number A,number B)',dict(Counter((h.count(2),h.count(3)) for z,h in enumerate(hub) if common>>z&1)))
print('common mask',hex(common),'union mask',hex(union))

def intact(m,ks):
    g = nx.cycle_graph(5)
    for i,k in enumerate(ks):
        off = 5+15*i
        g.update(nx.relabel_nodes(arm(rep[k]),lambda v:off+v))
        g.add_edge(i,off+4)
    assert nx.is_connected(g) and set(dict(g.degree()).values())=={3}
    cl = cnf(g)
    observed = 0
    witness = None
    with Solver(name='g3',bootstrap_with=cl) as s:
        for z,h in enumerate(hub):
            if s.solve(assumptions=[var(i,c) for i,c in enumerate(h)]):
                observed |= 1<<z
                if witness is None:
                    pos = set(s.get_model())
                    witness = [next(c for c in range(4) if var(v,c) in pos) for v in range(len(g))]
    assert observed==m
    print('intact layouts',[rep[k] for k in ks],'CNF clauses',len(cl),'hub mask',hex(m),
          'survivors',m.bit_count())
    if witness is not None:
        ds = dict(nx.all_pairs_shortest_path_length(g))
        mins = [min((ds[v][w] for v,w in combinations(range(len(g)),2)
                     if witness[v]==witness[w]==c),default=float('inf')) for c in range(4)]
        assert all(d>r for d,r in zip(mins,R))
        print('colouring',''.join(map(str,witness)),'class minima',mins)
for bound in sorted({min(dt),max(dt)}):
    key = next(key for key in dp if key[0].bit_count()==bound)
    intact(key[0],dp[key][2])
```
