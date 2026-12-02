```python
from functools import cache
from math import comb
from fractions import Fraction
from collections import defaultdict
from time import monotonic
import gc
import networkx as nx

D = 9

@cache
def canonical(adj):
    n = len(adj)
    def refine(cells):
        while True:
            new = []
            for cell in cells:
                bins = defaultdict(list)
                for v in cell:
                    bins[tuple((adj[v] & m).bit_count() for m in masks)].append(v)
                new.extend(tuple(bins[k]) for k in sorted(bins))
            new = tuple(new)
            if new == cells:
                return new
            cells = new
            masks = [sum(1 << v for v in c) for c in cells]
    def visit(cells):
        # Refine by neighbor counts; only individualize a class of non-twins.
        while True:
            masks = [sum(1 << v for v in c) for c in cells]
            new = []
            for c in cells:
                bins = defaultdict(list)
                for v in c:
                    bins[tuple((adj[v] & m).bit_count() for m in masks)].append(v)
                new.extend(tuple(bins[k]) for k in sorted(bins))
            if tuple(new) == cells:
                break
            cells = tuple(new)
        for i,c in enumerate(cells):
            a = c[0]
            if any((adj[a] ^ adj[b]) & ~((1 << a) | (1 << b)) for b in c[1:]):
                return min(visit(cells[:i] + ((v,),tuple(w for w in c if w != v)) + cells[i+1:]) for v in c)
        order = sum(cells, ())
        return tuple(sum(((adj[v] >> w) & 1) << j for j,w in enumerate(order)) for v in order)
    return visit((tuple(range(n)),))

# Gamma polynomial of 1+x+...+x^g in ambient degree g.
@cache
def interval_gamma(g):
    return tuple((-1)**i * comb(g-i,i) for i in range(g//2+1))

def add_product(dst, a, b, weight):
    for i,ai in enumerate(a):
        for j,bj in enumerate(b):
            dst[i+j] += weight*ai*bj

def compute(q):
    # Core labels: 0=hub, 1,...,q in cyclic rim order. Delete 01,02,12.
    edges = {tuple(sorted((i,1+i%q))) for i in range(1,q+1)}
    edges.update((0,i) for i in range(1,q+1))
    edges -= {(0,1),(0,2),(1,2)}
    full = (1 << (q+1))-1
    ids, reps = {}, {}

    @cache
    def graph(mask,k):
        vs = [v for v in range(q+1) if mask >> v & 1]
        g = nx.Graph()
        g.add_nodes_from(vs)
        g.add_edges_from((a,b) for a,b in edges if (mask>>a)&(mask>>b)&1)
        for a in range(q+1,q+1+k):
            g.add_edges_from((a,b) for b in vs if b < 3)
            g.add_edges_from((a,b) for b in range(q+1,a))
            g.add_node(a)
        return g

    @cache
    def atom(mask,k):
        g = graph(mask,k)
        vs = tuple(g)
        key = canonical(tuple(sum(1 << j for j,w in enumerate(vs) if g.has_edge(v,w)) for v in vs))
        if key not in ids:
            code = 1 << (4*len(ids))
            ids[key] = code
            reps[code] = (mask,k,len(vs)-1)
        return ids[key]

    @cache
    def block(mask,k):
        if mask.bit_count()+k == 1:
            return 0
        g = graph(mask,k)
        if not nx.is_connected(g):
            return None
        # The lower interval factors over the biconnected edge blocks.
        return sum(atom(sum(1 << v for v in s if v <= q),sum(v > q for v in s))
                   for s in nx.biconnected_components(g))

    @cache
    def dist(mask):
        # Row j counts rank-j connected partitions, by (active private labels,
        # lower-interval type). All those private labels must be nonsingletons.
        rows = [defaultdict(int) for _ in range(D+1)]
        if not mask:
            rows[0][0,0] = 1
            for n in range(2,2*D+1):
                for b in range(2,min(n,D+1)+1):
                    a, mult = block(0,b), comb(n-1,b-1)
                    for j in range(D+2-b):
                        for (k,t),w in tuple(rows[j].items()):
                            if k == n-b:
                                rows[j+b-1][n,t+a] += mult*w
            return rows
        first = mask & -mask
        rest = mask ^ first
        sub = rest
        while True:
            B = sub | first
            size = B.bit_count()
            for k in range(D+2-size):
                a = block(B,k)
                if a is None:
                    continue
                h = size+k-1
                rem = dist(mask ^ B)
                for j in range(D+1-h):
                    target = rows[j+h]
                    for (n,t),w in rem[j].items():
                        target[n+k,t+a] += comb(n+k,k)*w
            if not sub:
                break
            sub = (sub-1) & rest
        return rows

    def first_atom(t):
        return 1 << (4*((((t & -t).bit_length()-1)//4)))

    @cache
    def rank(t):
        if not t:
            return 0
        a = first_atom(t)
        return reps[a][2] + rank(t-a)

    @cache
    def lower(t):
        if not t:
            return {0:1}
        a = first_atom(t)
        out = defaultdict(int)
        if a == t:
            mask,k,j = reps[a]
            for row in dist(mask)[:j+1]:
                for (n,u),w in row.items():
                    if n <= k:
                        out[u] += comb(k,n)*w
        else:
            for u,c in lower(a).items():
                for v,b in lower(t-a).items():
                    out[u+v] += c*b
        assert out[t] == 1
        return out

    @cache
    def aug(t):
        if not t:
            return (1,)
        j = rank(t)
        out = [0]*(1+j//2)
        for u,w in lower(t).items():
            if u != t:
                g = j-rank(u)
                assert g > 0
                add_product(out,aug(u),interval_gamma(g),(-1)**(g+1)*w)
        return tuple(out)

    # Proposition 4.6 sums flags with weights determined by rank gaps.
    mass = []
    for j,row in enumerate(dist(full)):
        totals = defaultdict(lambda: [0]*(1+j//2))
        for (n,t),w in row.items():
            assert rank(t) == j
            dst = totals[n]
            for i,c in enumerate(aug(t)):
                dst[i] += w*c
        mass.append(totals)

    ans = {}
    for r in range(7,11):
        d,s,h = r-1,(r-1)//2,max(1,r-q)
        support = [[0]*(s+1) for _ in range(2*d+1)]
        for j in range(r):
            # Eliminate the top F* term in Prop. 4.7 using Prop. 4.6.
            g = r-j
            for n,vals in mass[j].items():
                add_product(support[n],vals,interval_gamma(g-1),(-1)**(g+1))
        def evaluate(m):
            return tuple(sum(comb(m,n)*row[i] for n,row in enumerate(support)) for i in range(s+1))
        vals = [evaluate(m) for m in range(h,h+2*d+1)]
        diff = []
        while vals:
            diff.append(vals[0])
            vals = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(vals,vals[1:])]
        u = 2*d+3
        assert evaluate(h+u) == tuple(sum(comb(u,k)*row[i] for k,row in enumerate(diff))
                                       for i in range(s+1))
        ans[r] = diff
    return ans

def scaled(p,c):
    a,b = -c.numerator,c.denominator
    s = len(p)-1
    return sum(v*a**i*b**(s-i) for i,v in enumerate(p))

def separators(rows):
    rows = [p for p in rows if any(p)]
    s = len(rows[0])-1
    if not all(p[0]>0 and p[-1]>0 for p in rows):
        return None
    for steps in (1,8,128):
        found = []
        for e in range(-24,17):
            base = Fraction(2)**e
            for j in range(steps):
                c = base*(steps+j)/steps
                sign = (-1)**(1+len(found))
                if all(sign*scaled(p,c)>0 for p in rows):
                    found.append(c)
                    if len(found)==s-1:
                        return found
    return None

allrows = {r:[] for r in range(7,11)}
for q in range(4,10):
    start = monotonic()
    ans = compute(q)
    for r,rows in ans.items():
        allrows[r].extend(rows)
        probes = separators(rows)
        print("q,r,h",q,r,max(1,r-q),"nonzero",sum(any(p) for p in rows),
              "probes",None if probes is None else list(map(str,probes)),
              "anchor Gamma",rows[0],flush=True)
        if probes is None:
            print("FALLBACK INPUT",q,r,rows,flush=True)
    gc.collect()
    print("seconds",q,round(monotonic()-start,2),flush=True)

for r,rows in allrows.items():
    cs = separators(rows)
    print("rank-wide",r,"probes",None if cs is None else list(map(str,cs)))
    if cs:
        nz = [p for p in rows if any(p)]
        print("strict sign minima", [min(p[0] for p in nz)] +
              [min((-1)**i*scaled(p,c) for p in nz) for i,c in enumerate(cs,1)] +
              [min(p[-1] for p in nz)])
```
