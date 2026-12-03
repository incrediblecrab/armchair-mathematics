```python
from functools import lru_cache
from itertools import combinations
from math import comb
from time import monotonic

# Delete the unique exception and restore any missing red joins between
# adjacent ordinary pentagon types. This only removes blue edges.
# Thus every order for one of the twelve quotients projects to an
# AP11-avoiding word for its corresponding 24-vertex ordinary profile.
profiles = [
    ((5, 5, 5, 4, 5), 6),
    ((5, 6, 5, 4, 4), 5),
    ((4, 6, 6, 4, 4), 1),
]

# L3,L5,L7,L9 mark the possible smallest ranks of standard blue paths
# of each length in the current prefix. On appending a new maximum x,
# extend an old path beginning at j by i,x whenever i<j and both i,j
# are blue to x. No constraints are imposed on nonedges of the path.
def below(c, u):
    return c & ((1 << (u.bit_length()-1))-1) if u else 0

def advance(c, layers):
    a,b,d,e = layers
    return (a | below(c,c), b | below(c,c&a),
            d | below(c,c&b), e | below(c,c&d))

zero = (0,0,0,0)
T = [(0,0,0),(0,0,0)]
ternary_nodes = {}
def ternary_node(k):
    if not any(k):
        return 0
    if k not in ternary_nodes:
        ternary_nodes[k] = len(T)
        T.append(k)
    return ternary_nodes[k]

@lru_cache(None)
def triple(n0,n1,n2):
    # Symbols 0 and 2 form the only red type-pair.
    rem = [n0,n1,n2]
    pos = [0,0,0]
    def visit(depth, layers):
        if depth == n0+n1+n2:
            return 1
        full = (1<<depth)-1
        compatible = (full^pos[2],full,full^pos[0])
        for x,c in enumerate(compatible):
            if rem[x] and (c&layers[3]) > (c&-c):
                # Even postponing x cannot destroy this copy.
                return 0
        kids = [0,0,0]
        bit = 1<<depth
        for x,c in enumerate(compatible):
            if rem[x]:
                rem[x] -= 1
                pos[x] ^= bit
                kids[x] = visit(depth+1,advance(c,layers))
                pos[x] ^= bit
                rem[x] += 1
        return ternary_node(tuple(kids))
    return visit(0,zero)

@lru_cache(None)
def tcount(v):
    return (0,1)[v] if v<2 else sum(tcount(j) for j in T[v])

def run(n, covered):
    print("ordinary profile", n, "covers", covered, "weighted quotients", flush=True)
    red = [(1<<((i-1)%5)) | (1<<((i+1)%5)) for i in range(5)]
    roots = []
    updates = [[] for _ in range(5)]
    for i in range(5):
        a,b,c = i,(i+3)%5,(i+1)%5
        if n[a]>n[c]:
            a,c = c,a
        roots.append(triple(n[a],n[b],n[c]))
        for sym,x in enumerate((a,b,c)):
            updates[x].append((i,sym))
    print("triple-projection language sizes", [tcount(v) for v in roots], flush=True)

    # If an untouched blue K10 has a prefix blue neighbour for every
    # possible class of its maximum, it inevitably extends to an AP11.
    tens = [(i,j) for i,j in combinations(range(5),2)
            if not (red[i]>>j&1) and n[i]+n[j]==10]
    ok = [not any(not (s & ((1<<i)|(1<<j))) and (s & ~red[i]) and (s & ~red[j])
                  for i,j in tens) for s in range(32)]

    # Intersect the five projection automata *backwards* as well as
    # forwards: discard states with no common full continuation.
    W = [(0,)*5,(0,)*5]
    intern = {}
    calls = 0

    @lru_cache(None)
    def join(states,seen):
        nonlocal calls
        calls += 1
        if all(v==1 for v in states):
            return 1
        kids = [0]*5
        for x in range(5):
            ns = seen | (1<<x)
            if not ok[ns]:
                continue
            t = list(states)
            for i,sym in updates[x]:
                t[i] = T[t[i]][sym]
                if not t[i]:
                    break
            else:
                kids[x] = join(tuple(t),ns)
        k = tuple(kids)
        if not any(k):
            return 0
        if k not in intern:
            intern[k] = len(W)
            W.append(k)
        return intern[k]

    root = join(tuple(roots),0)
    @lru_cache(None)
    def wcount(v):
        return (0,1)[v] if v<2 else sum(wcount(j) for j in W[v])
    print("joint states examined",calls,"live DAG nodes",len(W)-2,
          "joint complete words",wcount(root),flush=True)
    join.cache_clear()

    pos = [0]*5
    rem = list(n)
    word = []
    visited = [0]*25
    accepted = 0
    sample = []
    deadline = monotonic()+60
    class Budget(Exception):
        pass
    counter = 0
    def exact(v,depth,seen,cut,layers):
        nonlocal accepted,counter
        if not v:
            return
        visited[depth] += 1
        counter += 1
        if counter%32768==0 and monotonic()>deadline:
            raise Budget
        if v==1:
            assert depth==24
            accepted += 1
            if len(sample)<2:
                sample.append(tuple(word))
            return
        full = (1<<depth)-1
        cs = [full ^ (pos[(i-1)%5] | pos[(i+1)%5]) for i in range(5)]
        for x,c in enumerate(cs):
            if rem[x]:
                u = c & layers[3]
                if u>(c&-c) or (u>>cut):
                    # u>>cut detects a reflected AP10 starting at x
                    # strictly after the prefix's first red edge.
                    return
        bit = 1<<depth
        for x,child in enumerate(W[v]):
            if child:
                assert rem[x]
                rem[x] -= 1
                pos[x] ^= bit
                word.append(x)
                exact(child,depth+1,seen|1<<x,
                      depth+1 if cut==25 and (seen&red[x]) else cut,
                      advance(cs[x],layers))
                word.pop()
                pos[x] ^= bit
                rem[x] += 1
    try:
        exact(root,0,0,25,zero)
    except Budget:
        print("partial exact scan; not exhausted",flush=True)
    else:
        print("exhausted exact ordinary orders",flush=True)
    print("accepted ordinary words",accepted,"visited by length",visited,
          "first samples",sample,flush=True)

for n,k in profiles:
    run(n,k)
```
