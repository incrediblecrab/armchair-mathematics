```python
from itertools import combinations, combinations_with_replacement, product
from functools import cache
from collections import Counter
import networkx as nx

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def append(g,m):
    return tuple(a | (((m>>v)&1)<<len(g)) for v,a in enumerate(g))+(m,)

H = tuple((1<<((i-1)%6)) | (1<<((i+1)%6)) for i in range(6))
ROOT = (1,2,3)
OPEN = ((0,2,4),(0,1,2),(2,3,4))
def p6(g):
    def dfs(v,free,left):
        if not left:
            return True
        return any(dfs(w,free & ~(g[v] | (1<<v)),left-1) for w in bits(free & g[v]))
    return any(dfs(v,((1<<len(g))-1) ^ (1<<v),5) for v in range(len(g)))

# If all exterior vertices form a clique containing a zero, a P6 uses
# at most two of them. Thus *pairwise* mask compatibility is sufficient.
masks = tuple(m for m in range(64) if not p6(append(H,m)))
gate = tuple(m for m in masks if m and not p6(append(append(H,m),64)))
K = nx.Graph()
K.add_nodes_from(gate)
for a,b in combinations(gate,2):
    if not p6(append(append(H,a),64+b)):
        K.add_edge(a,b)
maximal = sorted(tuple(sorted(s)) for s in nx.find_cliques(K))
print("Nondominating hole with clique exterior: gateway labels/maximal mask supports",
      len(gate),len(maximal),"sizes",sorted(Counter(map(len,maximal)).items()),flush=True)

# When confined to H, a safe first visit to any gateway gives a safe move
# to zero on the following robber turn. Treat that event as a terminal win.
P = tuple(combinations_with_replacement(range(6),3))
ix = {C:i for i,C in enumerate(P)}
guard = [sum(1<<v for v in set(C)) for C in P]
dom = [a|H[C[0]]|H[C[1]]|H[C[2]] for a,C in zip(guard,P)]
M = [tuple(sorted({ix[tuple(sorted(t))] for t in product(
    *(tuple(bits(H[v]|(1<<v))) for v in C))})) for C in P]
N = [H[v]|(1<<v) for v in range(6)]
@cache
def expand(s):
    b = 0
    for v in bits(s):
        b |= N[v]
    return b

def confined(support,mid=2):
    W = [63 & ~d for d in dom]
    exits = []
    for c in guard:
        s = 0
        for m in support:
            if not m&c:
                s |= m
        exits.append(s)
    root = ix[tuple(sorted(((mid-1)%6,mid,(mid+1)%6)))]
    r = 1<<((mid+3)%6)
    rank = None
    h = 1
    while True:
        if rank is None and not W[root]&r:
            rank = h
        near = [expand(s)|x for s,x in zip(W,exits)]
        new = []
        for i,s in enumerate(W):
            for d in M[i]:
                s &= near[d]
                if not s:
                    break
            new.append(s)
        if W==new:
            return rank
        W = new
        h += 1

# Separate single-gateway calculation. If a reachable cop goes to a
# vertex x dominating the entire exterior and stays there, ignore every
# exterior vertex except x. No reply to that opening can leave the cycle.
# This bound applies EVEN IF the other exterior vertices are not a clique.
def enter_rank(m):
    g = append(H,m)
    A = tuple(a|(1<<i) for i,a in enumerate(g))
    pair = tuple(combinations_with_replacement(range(6),2))
    ids = {c:i for i,c in enumerate(pair)}
    Z = [63 & ~(A[a]|A[b]|m) for a,b in pair]
    mv = [tuple({ids[tuple(sorted(t))] for t in product(
        *(tuple(bits(N[v])) for v in C))}) for C in pair]
    dest = set()
    for j in range(3):
        if (m>>ROOT[j])&1:
            others = ROOT[:j]+ROOT[j+1:]
            dest.update(ids[tuple(sorted(t))] for t in product(
                *(tuple(bits(N[v])) for v in others)))
    if not dest:
        return None,None
    for h in range(2,20):
        near = [expand(s) for s in Z]
        win = [pair[d] for d in dest if not near[d]&32]
        if win:
            return h,min(win)
        new = []
        for i,s in enumerate(Z):
            for d in mv[i]:
                s &= near[d]
            new.append(s)
        if new==Z:
            return None,None
        Z = new
print("Capture turns if first move enters then camps on a gateway dominating exterior:",
      sorted(Counter(enter_rank(m)[0] for m in gate).items()),flush=True)

# It suffices to test maximal supports for confinement: adding a gateway
# adds robber moves without altering any of the cycle-confined cop moves.
classes = Counter()
losers = []
for support in maximal:
    h = confined(support)
    classes[h] += 1
    if h is None:
        losers.append(support)
print("All maximal clique completions, confined root ranks:",dict(classes),flush=True)

def build(support):
    g = append(H,0)
    for m in support:
        g = append(g,m|(((1<<len(g))-1)^63))
    return g

def fixed(g,k,off):
    n = len(g)
    N = [a|(1<<v) for v,a in enumerate(g)]
    ps = tuple(C for C in combinations_with_replacement(range(n if off else 6),k)
               if sum(v>=6 for v in C)<=off)
    ids = {C:i for i,C in enumerate(ps)}
    W,mv = [],[]
    for C in ps:
        d = 0
        for v in C:
            d |= N[v]
        W.append(((1<<n)-1)&~d)
        mv.append(tuple({ids[D] for t in product(*(tuple(bits(N[v])) for v in C))
                         if (D:=tuple(sorted(t))) in ids}))
    rank = [None]*4
    h = 1
    while True:
        near = {}
        for s in set(W):
            a = 0
            for v in bits(s):
                a |= N[v]
            near[s] = a
        z = [near[s] for s in W]
        if k==3:
            if rank[0] is None and not W[ids[ROOT]]&32:
                rank[0] = h
            for j,D in enumerate(OPEN,1):
                if rank[j] is None and not z[ids[D]]&32:
                    rank[j] = h+1
        new = []
        for i,s in enumerate(W):
            for d in mv[i]:
                s &= z[d]
                if not s:
                    break
            new.append(s)
        if new==W:
            return rank,(len(ps),sum(s.bit_count() for s in W),min(s.bit_count() for s in W))
        W = new
        h += 1

if losers:
    small = []
    for support in losers:
        s = list(support)
        for m in support:
            t = [v for v in s if v!=m]
            if confined(t) is None:
                s = t
        small.append(tuple(s))
    s = min(small,key=lambda a:(len(a),a))
    g = build(s)
    assert not p6(g)
    print("Explicit clique obstruction: C6 plus exterior clique of masks",(0,)+s,flush=True)
    for k,off in ((3,0),(3,1),(3,3),(2,2),(1,1)):
        print(" cops,maximum off cycle",k,off,"ranks and placements/fixed states/min",
              fixed(g,k,off),flush=True)
else:
    # Each support is realized by a graph, so the worst confined bound is sharp.
    s = next(s for s in maximal if confined(s)==max(classes))
    s = list(s)
    for m in tuple(s):
        t = [v for v in s if v!=m]
        if confined(t)==max(classes):
            s = t
    g = build(s)
    assert not p6(g)
    print("Sharp confined time witness: C6 plus clique of masks",(0,)+tuple(s),
          "direct fixed point",fixed(g,3,0),flush=True)
```
