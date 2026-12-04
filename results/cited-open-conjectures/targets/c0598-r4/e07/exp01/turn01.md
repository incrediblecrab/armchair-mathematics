```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import networkx as nx
import numpy as np

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length() - 1
        m ^= t

def extend_cycle(masks):
    g = nx.cycle_graph(6)
    for v, m in enumerate(masks, 6):
        assert 0 <= m < 1 << v
        g.add_node(v)
        g.add_edges_from((u, v) for u in bits(m))
    return g

def closed(g):
    return [sum(1 << u for u in g[v]) | (1 << v) for v in range(len(g))]

def path_counts(N):
    n = len(N)
    count = [0] * 7
    def visit(x, allowed, length):
        count[length] += 1
        if length < 6:
            for y in bits(allowed & N[x]):
                visit(y, allowed & ~N[x], length + 1)
    for x in range(n):
        visit(x, ((1 << n) - 1) ^ (1 << x), 1)
    return count[5] // 2, count[6] // 2

def maximal_dominating_bicliques(g, N):
    # A clique in the role graph assigns distinct vertices to two sides.
    # Within-side edges of the original graph are immaterial.
    n = len(g)
    h = nx.Graph()
    h.add_nodes_from(range(2*n))
    for shift in (0, n):
        h.add_edges_from(combinations(range(shift, shift+n), 2))
    for i, j in g.edges():
        h.add_edges_from(((i, j+n), (j, i+n)))
    out = set()
    for c in nx.find_cliques(h):
        a = tuple(sorted(v for v in c if v < n))
        b = tuple(sorted(v-n for v in c if v >= n))
        if not a or not b or a > b:
            continue
        cover = 0
        for v in a+b:
            cover |= N[v]
        if cover == (1 << n)-1:
            out.add((a,b))
    return sorted(out)

def anchor_test(N, A, B):
    n = len(N)
    full = (1 << n)-1
    outside = full ^ sum(1 << v for v in A+B)
    # Components can be packed in one mask: N[r] cannot cross between
    # exterior components when restricted to exterior replies.
    masks = sorted({outside & ~(N[a] | N[b]) for a in A for b in B})
    @lru_cache(None)
    def reach(m):
        ans = 0
        for r in bits(m):
            ans |= N[r]
        return ans
    S = [outside & ~t for t in N]
    hist = []
    while True:
        hist.append(sum(t.bit_count() for t in S))
        survive = []
        for sy in S:
            u = outside
            for m in masks:
                u &= reach(sy & m)
                if not u:
                    break
            survive.append(u)
        T = []
        for x, row in enumerate(S):
            for y in bits(N[x]):
                row &= survive[y]
                if not row:
                    break
            T.append(row)
        if S == T:
            break
        S = T
    rows = [(S[x] & ~(N[a] | N[b]), a, b, x)
            for a in A for b in B for x in range(n)]
    nonempty = sum(bool(t[0]) for t in rows)
    return nonempty, len(rows), hist, next((tuple([list(bits(m)),a,b,x])
                                             for m,a,b,x in rows if m), None)

def unrestricted(N, k):
    n = len(N)
    full = (1 << n)-1
    shape = (n,)*k
    W = np.full(shape, full, dtype=np.uint64)
    for axis in range(k):
        dims = [1]*k
        dims[axis] = n
        W &= np.array([full ^ t for t in N],dtype=np.uint64).reshape(dims)
    ix = tuple(np.array(z) for z in zip(*combinations_with_replacement(range(n),k)))
    hist = []
    while True:
        v = W[ix]
        sizes = [int(m).bit_count() for m in v]
        hist.append((sum(bool(z) for z in sizes), sum(sizes), min(sizes)))
        R = np.zeros_like(W)
        for r, m in enumerate(N):
            R |= ((W >> np.uint64(r)) & np.uint64(1)) * np.uint64(m)
        for axis in range(k):
            R = np.stack([np.bitwise_and.reduce(np.take(R,list(bits(m)),axis=axis),
                                                 axis=axis) for m in N], axis=axis)
        T = W & R
        if np.array_equal(W,T):
            return hist
        W = T

I = extend_cycle([34,82,100,73,896,1261,3154,1124,1097])
II = extend_cycle([42,82,100,73,896,1590,1307,1197,9298,5220,3145])
attached = nx.Graph()
attached.add_edges_from(combinations(range(4),2))
attached.add_edges_from(combinations(range(4,8),2))
attached.add_edges_from((i,i+4) for i in range(4))
attached.add_edges_from((8+i,8+(i+1)%4) for i in range(4))
attached.add_edges_from((3,i) for i in range(8,12))
III = extend_cycle([42,64,244,498,1001,2028,1638,5733,15706,32729,
                    64854,131029,228173,442323,1014603])

for label,g in [('I',I),('II',II),('attached hole',attached),('confined-cycle example',III)]:
    N = closed(g)
    assert nx.is_connected(g)
    print('\nGRAPH',label,'n,m',len(g),g.number_of_edges(),'induced P5,P6',path_counts(N))
    all_ab = maximal_dominating_bicliques(g,N)
    status = Counter()
    samples = {}
    rounds = Counter()
    for A,B in all_ab:
        s,total,hist,witness = anchor_test(N,A,B)
        category = 'all rows empty' if not s else ('all rows survive' if s==total else 'mixed')
        status[category] += 1
        rounds[category,len(hist)-1] += 1
        samples.setdefault(category,(A,B,s,total,hist,witness))
    print('maximal dominating bicliques',len(all_ab),'outcomes',dict(status),
          'strict iteration histogram',dict(rounds))
    print('example per outcome (A,B,nonempty,total,S sizes,first survivor [robbers,a,b,x])',
          samples)
    if label == 'attached hole':
        print('specified sides (0,3)|(1,2):',anchor_test(N,(0,3),(1,2)))
    for k in (1,2,3):
        hist = unrestricted(N,k)
        print('unrestricted',k,'(nonempty multiset rows, total states, minimum row size)',hist)
        if hist[-1][2] == 0:
            print('exact cop number',k)
            break
```
