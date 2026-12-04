```python
from itertools import product, permutations
from collections import Counter
from functools import lru_cache
from time import monotonic

# Unbounded clique sizes. Test the extremal case in which a guard x
# misses exactly three vertices of A and has at least one neighbor p in A.
# Keep only x,p,A0,A1,A2 and the vertices of B,C missed by x.
# Every remaining B or C vertex has at most one neighbor among A0,A1,A2:
# guards x and that vertex must leave two of the three for a C4.
# Its label is 0 for no neighbor, and 1,2,3 for the indicated neighbor.
def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def add(G, m):
    n = len(G)
    return tuple(v | (((m >> i) & 1) << n) for i,v in enumerate(G)) + (m,)

def p6(G):
    def dfs(v, allowed, left):
        opts = G[v] & allowed
        if left == 1:
            return bool(opts)
        keep = allowed & ~G[v]
        return any(dfs(y, keep, left-1) for y in bits(opts))
    full = (1 << len(G))-1
    return any(dfs(v, full ^ (1<<v), 5) for v in range(len(G)))

# Seed a matching between B and C for the guard pair (x,p).
# Vertices 0,1 = x,p; 2,3,4 = A0,A1,A2; 5,6 = B; 7,8 = C.
core = ()
for m in (0,1,2,6,14):
    core = add(core,m)
def seed(labels):
    G = core
    for lab, fixed in zip(labels,(0,1<<5,1<<5,(1<<6)|(1<<7))):
        G = add(G, fixed | ((1<<(1+lab)) if lab else 0))
    return G

def key(L):
    # Simultaneously exchange matching endpoints, exchange clique names,
    # and permute the three labels in A.
    out = []
    for ind in ((0,1,2,3),(1,0,3,2),(2,3,0,1),(3,2,1,0)):
        for perm in permutations((1,2,3)):
            f = (0,)+perm
            out.append(tuple(f[L[i]] for i in ind))
    return min(out)

seeds = Counter(key(L) for L in product(range(4),repeat=4))
print("root labelings / symmetry classes:", sum(seeds.values()),len(seeds))
roots = [L for L in sorted(seeds) if not p6(seed(L))]
print("P6-free seed labelings / classes:",sum(seeds[L] for L in roots),len(roots))
print("surviving canonical labels:",roots,flush=True)

# For each v in B or C, guards x,v need two distinct nonzero labels in
# the opposite clique, both missed by v and different from v's label.
# Only add a vertex when the needed label has no existing witness.
# New vertices have no unspecified edges except to p and to vertices
# of the opposite clique other than v: enumerate all these edges.
deadline = monotonic()+205
def examine(G, sides, labels, depth, stats):
    if monotonic() >= deadline:
        raise TimeoutError
    stats["nodes"] += 1
    best = None
    for h,vside in enumerate(sides):
        v = 5+h
        opp = tuple(5+i for i,u in enumerate(sides) if u != vside)
        found = {labels[u-5] for u in opp if not ((G[v]>>u)&1)}
        required = {1,2,3} - {labels[h]}
        have = required & found
        if len(have) >= 2:
            continue
        if depth == 0:
            return "open"
        missing = sorted(required-have)
        # When both remaining nonzero labels are mandatory, choose the
        # one with fewer legal extensions. For an unlabeled guard the
        # next label is existential, so take the union instead.
        groups = []
        same = sum(1<<(5+i) for i,s in enumerate(sides) if s != vside)
        free = 2 | sum(1<<(5+i) for i,s in enumerate(sides)
                       if s == vside and i != h)
        for lab in missing:
            opts = []
            sub = free
            while True:
                N = same | (1<<(lab+1)) | sub
                H = add(G,N)
                if not p6(H):
                    opts.append((H,sides+(1-vside,),labels+(lab,)))
                if not sub:
                    break
                sub = (sub-1)&free
            groups.append(opts)
        choices = (min(groups,key=len) if len(required)==2
                   else [o for group in groups for o in group])
        if not choices:
            stats["immediate contradictions"] += 1
            return "dead"
        if best is None or len(choices)<len(best):
            best = choices
    if best is None:
        stats["locally complete"] += 1
        return "local"
    status = "dead"
    for H,S,L in best:
        result = examine(H,S,L,depth-1,stats)
        if result == "local":
            return result
        if result == "open":
            # An open branch suffices to keep this root at this depth.
            return result
    return status

live = roots
local = []
for depth in range(1,11):
    if not live:
        break
    nxt = []
    stats = Counter()
    closed = []
    try:
        for L in live:
            outcome = examine(seed(L),(0,0,1,1),L,depth,stats)
            if outcome == "open":
                nxt.append(L)
            elif outcome == "dead":
                closed.append(L)
            else:
                local.append(L)
    except TimeoutError:
        print("partial depth",depth,"proved closed",closed,
              "local",local,"stats",dict(stats))
        break
    print("depth",depth,"closed",closed,"open",nxt,"cumulative local",local,
          "stats",dict(stats),flush=True)
    live = nxt
```
