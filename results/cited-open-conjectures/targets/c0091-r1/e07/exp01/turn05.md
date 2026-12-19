```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from time import monotonic

# Find the genuinely new width-six excursions. Discard a fragment only if
# the SAME vertices and edges can be reordered to split it at width <= 4.
# Left and right terminals are separately unordered; untouched wires survive.
start = monotonic()
left0 = (-1, -2, -3, -4)
empty = ((), (), left0)  # internal adjacency masks, attached left stubs, open ports

def add(H, I):
    adj, pins, ports = H
    ends = [ports[i] for i in I]
    if len(set(ends)) != len(ends):
        return None
    n = len(adj)
    a = list(adj) + [0]
    for v in ends:
        if v >= 0:
            a[v] |= 1 << n
            a[n] |= 1 << v
    p = tuple(v for i, v in enumerate(ports) if i not in I) + (n,)*(3-len(I))
    return tuple(a), pins + (tuple(v for v in ends if v < 0),), p

def rung(H, i, j):
    a = add(H, (i,))
    # Old ports stay in order after the consumed one is removed. The last
    # port is one of the two from the first new vertex.
    return add(a, (j-1, len(a[2])-1))

def bitids(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def canon(H):
    adj, pins, ports = H
    n = len(adj)
    label = [(len(pins[i]), ports.count(i)) for i in range(n)]
    nbr = [tuple(bitids(a)) for a in adj]
    def compress(x):
        d = {v:i for i,v in enumerate(sorted(set(x)))}
        return tuple(d[v] for v in x)
    def visit(c):
        while True:
            new = compress([(c[i], tuple(sorted(c[j] for j in nbr[i]))) for i in range(n)])
            if new == c:
                break
            c = new
        groups = {}
        for i,k in enumerate(c):
            groups.setdefault(k, []).append(i)
        ties = [v for v in groups.values() if len(v)>1]
        if not ties:
            order = sorted(range(n), key=c.__getitem__)
            return tuple((label[i], sum(1 << c[j] for j in nbr[i])) for i in order)
        g = min(ties, key=lambda x:(len(x),c[x[0]]))
        return min(visit(compress([(c[i], int(i==u)) for i in range(n)])) for u in g)
    return sum(v < 0 for v in ports), visit(compress(label))

def splits(H):
    adj, pins, _ = H
    n = len(adj)
    end = (1 << n)-1
    lc = tuple(map(len,pins))
    @lru_cache(None)
    def dfs(mask, width, split):
        if mask == end:
            return split
        moves = []
        for v in bitids(end ^ mask):
            k = lc[v] + (adj[v] & mask).bit_count()
            w = width + 3 - 2*k
            if k and w <= 6:
                nxt = mask | 1 << v
                cut = nxt != end and nxt.bit_count()%2 == 0 and w <= 4
                moves.append((not cut, w, nxt))
        return any(dfs(nxt,w,split or not nocut) for nocut,w,nxt in sorted(moves))
    ans = dfs(0,4,False)
    dfs.cache_clear()
    return ans

def classify(store, seen, H):
    key = canon(H)
    if key in seen:
        return
    seen.add(key)
    if not splits(H):
        store.append(H)

first = add(empty, (0,))
layer = [first]
returns = {}
print("r = consecutive rungs; counts modulo separate permutations of left and right stubs", flush=True)
for r in range(12):
    closed = {2:[], 4:[]}
    cs = {2:set(), 4:set()}
    nxt, ns = [], set()
    for z,H in enumerate(layer):
        if monotonic()-start > 153:
            print("structural budget at r",r,"parent",z,"of",len(layer),flush=True)
            break
        for k in (2,3):
            w = 5+3-2*k
            for I in combinations(range(5), k):
                A = add(H,I)
                if A is not None:
                    classify(closed[w],cs[w],A)
        for i,j in combinations(range(5),2):
            A = rung(H,i,j)
            assert A is not None
            classify(nxt,ns,A)
    else:
        returns[r] = closed
        print("r",r,"irreducible open",len(layer),
              "return candidates 2/4",tuple(len(cs[w]) for w in (2,4)),
              "irreducible returns 2/4",tuple(len(closed[w]) for w in (2,4)),
              "irreducible next",len(nxt),"elapsed",round(monotonic()-start,2),flush=True)
        layer = nxt
        if not layer:
            break
        continue
    break

# Close genuinely new excursions on an edge with two ports per endpoint.
# At width two the right cap is K4 minus an edge, at its two degree-two
# vertices. Try every gluing modulo the cap automorphisms.
pairings = tuple(tuple(int(i not in (0,k)) for i in range(4)) for k in (1,2,3))

def graphs(H):
    adj,pins,ports = H
    n = len(adj)
    edges = [(i,j) for i,a in enumerate(adj) for j in bitids(a) if i<j]
    lbase,rbase = n,n+2
    if len(ports)==4:
        size = n+4
        right = [(rbase,rbase+1)]
        choices = pairings
    else:
        size = n+6
        right = [(rbase+i,rbase+j) for i,j in combinations(range(4),2) if (i,j)!=(0,1)]
        choices = [(0,1)]
    for left in pairings:
        e = edges+[(lbase,lbase+1)]+right+[(v,lbase+left[-1-x])
                                           for v,ls in enumerate(pins) for x in ls]
        for target in choices:
            a = [set() for _ in range(size)]
            for u,v in e+[(v if v>=0 else lbase+left[-1-v],rbase+target[j])
                          for j,v in enumerate(ports)]:
                if u==v or u in a[v]:
                    break
                a[u].add(v)
                a[v].add(u)
            else:
                assert all(len(s)==3 for s in a)
                yield tuple(tuple(sorted(s)) for s in a)

def solve(g, cap):
    # Greedy fixed branching order; restricted-growth strings remove only
    # palette permutations. Count all surviving prefixes on a failed search.
    n = len(g)
    order = []
    left = set(range(n))
    while left:
        u = max(sorted(left),key=lambda v:(sum(j not in left for j in g[v]),
                    sum(sum(i not in left for i in g[j]) for j in g[v])))
        left.remove(u)
        order.append(u)
    c = [-1]*n
    levels = [0]*(n+1)
    def dfs(i,h):
        levels[i] += 1
        if i==n:
            return tuple(c)
        u = order[i]
        for x in range(min(h+1,cap)):
            if any(c[v]==x for v in g[u]):
                continue
            c[u]=x
            for v in g[u]:
                a,b,d = (c[j] for j in g[v])
                if min(a,b,d)>=0 and (int(a==b)+int(a==d)+int(b==d)!=1):
                    break
            else:
                result = dfs(i+1,max(h,x+1))
                if result is not None:
                    return result
            c[u]=-1
        return None
    return dfs(0,0),order,levels

def closures():
    for r,byw in returns.items():
        seen = set()
        counts = Counter()
        for w,frags in byw.items():
            for idx,H in enumerate(frags):
                if monotonic()-start>267:
                    print("colour budget r",r,"return width",w,"fragment",idx,"of",len(frags),
                          "partial counts",dict(counts),flush=True)
                    return
                for g in graphs(H):
                    if g in seen:
                        continue
                    seen.add(g)
                    c,order,levels = solve(g,4)
                    if c is not None:
                        assert all(c[i] not in {c[j] for j in a} and len({c[j] for j in a})==2
                                   for i,a in enumerate(g))
                        counts[w,"four"] += 1
                    else:
                        u,_,unlev = solve(g,len(g))
                        if u is not None:
                            assert all(u[i] not in {u[j] for j in a} and len({u[j] for j in a})==2
                                       for i,a in enumerate(g))
                            print("HIT adjacency",g,"colouring",u,"four branching order",order,
                                  "four prefix counts",levels,flush=True)
                            return
                        counts[w,"impossible"] += 1
                        if counts[w,"impossible"]==1:
                            print("first all-palette failure r",r,"exit",w,"adjacency",g,
                                  "order",order,"four",levels,"unrestricted",unlev,flush=True)
        print("exact closures r",r,"distinct labelled adjacency lists by exit/result",dict(counts),
              "elapsed",round(monotonic()-start,2),flush=True)
closures()
```
