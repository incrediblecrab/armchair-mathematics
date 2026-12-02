```python
from collections import Counter, deque
from functools import lru_cache
import networkx as nx

S = (1, 1, 2, 3)
X, Y, C = 0, 1, 2
ports = ((0, 1), (5, 6), (0, 5))
P = nx.Graph()
for i in range(5):
    P.add_edges_from([(i, (i+1) % 5), (5+i, 5+(i+2) % 5), (i, 5+i)])
cap = P.copy()
cap.remove_edge(0, 5)
B = cap.copy()
B.remove_edge(1, 6)
pieces = (B, B, cap)

def distances(g):
    return dict(nx.all_pairs_shortest_path_length(g, cutoff=3))

def enumerate_states(g):
    d = distances(g)
    n = len(g)
    prev = [[[j for j in range(i) if d[i].get(j, 4) <= r]
             for r in S] for i in range(n)]
    a = []
    def visit(i):
        if i == n:
            yield tuple(a)
            return
        for c in range(4):
            if all(a[j] != c for j in prev[i][c]):
                a.append(c)
                yield from visit(i+1)
                a.pop()
    return tuple(visit(0))

bs, cs = enumerate_states(B), enumerate_states(cap)
states = (bs, bs, cs)
print("labelled states: block,cap =", len(bs), len(cs))
print("opposite port distances =", [[nx.shortest_path_length(B,i,j)
                                      for j in ports[Y]] for i in ports[X]])

def graph(sides, seams):
    g = nx.Graph()
    for k, side in enumerate(sides):
        g.add_edges_from((10*k+i, 10*k+j) for i,j in pieces[side].edges())
    for k,u,l,v,t in seams:
        g.add_edges_from((10*k+ports[u][h], 10*l+ports[v][h^t]) for h in (0,1))
    return g

@lru_cache(None)
def relation(u,v,t=0):
    d = distances(graph((u,v), [(0,u,1,v,t)]))
    left, right = states[u], states[v]
    def local_checks(off):
        return [(i,j,d[i+off][j+off]) for i in range(10) for j in range(i)
                if j+off in d[i+off]]
    def ok(a, checks):
        return all(a[i] != a[j] or dij > S[a[i]] for i,j,dij in checks)
    lc, rc = local_checks(0), local_checks(10)
    right_valid = sum(1<<k for k,b in enumerate(right) if ok(b,rc))
    col = [[sum(1<<k for k,b in enumerate(right) if b[j] == c)
            for c in range(4)] for j in range(10)]
    forbidden = [[0]*4 for _ in range(10)]
    for i in range(10):
        for j in range(10):
            dij = d[i].get(10+j,4)
            for c in range(4):
                if dij <= S[c]:
                    forbidden[i][c] |= col[j][c]
    rows = []
    for a in left:
        m = right_valid if ok(a,lc) else 0
        for i,c in enumerate(a):
            m &= ~forbidden[i][c]
        rows.append(m)
    return tuple(rows)

@lru_cache(32768)
def image(u,v,m):
    rows = relation(u,v)
    out = 0
    while m:
        bit = m & -m
        out |= rows[bit.bit_length()-1]
        m ^= bit
    return out

def ring_graph(w,t):
    return graph(w, [(i,1-w[i],(i+1)%len(w),w[(i+1)%len(w)],
                      t if i+1 == len(w) else 0) for i in range(len(w))])

def cap_graph(w):
    seq = (C,)+w+(C,)
    return graph(seq, [(i,C if s==C else 1-s,i+1,seq[i+1],0)
                       for i,s in enumerate(seq[:-1])])

def global_check(g):
    from pysat.solvers import Solver
    var = lambda i,c: 4*i+c+1
    clauses = []
    for i in g:
        clauses.append([var(i,c) for c in range(4)])
        clauses.extend([-var(i,c),-var(i,b)] for c in range(4) for b in range(c))
    for i,ds in distances(g).items():
        for j,dij in ds.items():
            if j < i:
                clauses.extend([-var(i,c),-var(j,c)] for c,r in enumerate(S) if dij <= r)
    with Solver(bootstrap_with=clauses) as solver:
        sat = solver.solve()
    print("global check: n,m,connected,degrees,Petersen,CNF clauses,SAT =",
          len(g), g.number_of_edges(), nx.is_connected(g), sorted(set(dict(g.degree()).values())),
          nx.is_isomorphic(g,P), len(clauses), sat)

for t in (0,1):
    g = ring_graph((0,),t)
    print("one-block closure: twist, count, Petersen =",t,len(enumerate_states(g)),
          nx.is_isomorphic(g,P))

print("seam ordered-pair counts (straight,swapped):",
      {(u,v):tuple(sum(m.bit_count() for m in relation(u,v,t)) for t in (0,1))
       for u in range(3) for v in range(u,3)})

def capped_search():
    initial = (1<<len(cs))-1
    queue = deque([((),C,initial)])
    seen = {(C,initial)}
    records = []
    while queue:
        w,u,m = queue.popleft()
        end = image(u,C,m)
        records.append((''.join(map(str,w)),m.bit_count(),end.bit_count()))
        if not end:
            print("CAPPED FAILURE: word,reachable sizes,end =",w,
                  [initial.bit_count()]+[r[1] for r in records if r[0] and
                                         ''.join(map(str,w)).startswith(r[0])],0)
            q,mask = C,initial
            for v in w:
                mask = image(q,v,mask)
                print(" prefix ending orientation, exact state mask (lex order) =",v,hex(mask))
                q = 1-v
            global_check(cap_graph(w))
            return
        for v in (0,1):
            key = (1-v,image(u,v,m))
            if key not in seen:
                seen.add(key)
                queue.append((w+(v,),*key))
    print("ALL capped words pass; distinct (outgoing side,reachable subset) =",len(seen),
          "; representative (word,reachable,compatible cap states) =",records[:40])

def ring_search(first):
    queue = deque()
    seen = set()
    for v in (0,1):
        rows = relation(1-first,v)
        queue.append(((first,v),rows))
        seen.add((v,rows))
    levels = Counter()
    mins = {}
    while queue:
        w,rows = queue.popleft()
        last = w[-1]
        levels[len(w)] += 1
        for t in (0,1):
            close = relation(first,1-last,t)
            h = sum(bool(a & b) for a,b in zip(rows,close))
            mins[t] = min(mins.get(t,len(bs)),h)
            if not h:
                print("RING FAILURE: orientation word,closing twist,Boolean trace =",w,t,0)
                global_check(ring_graph(w,t))
                return
        for v in (0,1):
            child = tuple(image(1-last,v,m) for m in rows)
            key = (v,child)
            if key not in seen:
                seen.add(key)
                queue.append((w+(v,),child))
        if len(seen) > 4000:
            print("ring closure resource cutoff; first,processed by length,min diagonal counts =",
                  first,dict(levels),mins)
            return
    print("ALL rings of length >=2 pass for first orientation",first,
          "; distinct (last orientation,product) by shortest length =",dict(levels),
          "; minimum number of feasible initial states by twist =",mins)

capped_search()
for first in (0,1):
    ring_search(first)
```
