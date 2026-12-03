```python
from collections import Counter
from itertools import combinations
import networkx as nx

# Generate sphere triangulations by inverse edge contraction. Splitting x
# moves a nonempty proper interval of its incident faces to the new vertex.
def rotations(F, n):
    nxt = [{} for _ in range(n)]
    for a,b,c in F:
        for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
            nxt[x][y] = z
    out = []
    for r in nxt:
        a = min(r)
        p = [a]
        while r[p[-1]] != a:
            p.append(r[p[-1]])
        assert len(p) == len(r)
        out.append(tuple(p))
    return out

def key(R):
    # For each eligible directed root edge and orientation, give vertices
    # discovery labels, recording all rotations in the transport order.
    tag = min((len(p),len(R[b])) for p in R for b in p)
    roots = [(a,b) for a,p in enumerate(R) for b in p
             if (len(p),len(R[b])) == tag]
    best = None
    for a,b in roots:
        for s in (1,-1):
            order = [a]
            label = {a:0}
            parent = [b]
            code = []
            for t,x in enumerate(order):
                p = R[x]
                j = p.index(parent[t])
                code.append(len(p))
                for i in range(len(p)):
                    y = p[(j+s*i) % len(p)]
                    if y not in label:
                        label[y] = len(order)
                        order.append(y)
                        parent.append(x)
                    code.append(label[y])
            z = bytes(code)
            if best is None or z < best:
                best = z
    return best

def grow(level,n):
    out = {}
    for F,R in level:
        for x,p in enumerate(R):
            outer = [f for f in F if x not in f]
            for i,j in combinations(range(len(p)),2):
                newF = tuple(outer + [(n if i<=t<j else x,
                                        a,p[(t+1)%len(p)])
                                       for t,a in enumerate(p)]
                             + [(x,p[i],n),(x,n,p[j])])
                newR = rotations(newF,n+1)
                k = key(newR)
                if k not in out:
                    out[k] = (newF,newR)
    return list(out.values())

def clique(A,S):
    mask = sum(1<<x for x in S)
    for x in S:
        A[x] |= mask ^ (1<<x)

def core4(A):
    live = (1<<len(A))-1
    while True:
        keep = sum(1<<i for i,p in enumerate(A)
                   if (p & live).bit_count() >= 4 and live>>i&1)
        if live == keep:
            return live
        live = keep

def colorable(A,live):
    avail = [15]*len(A)
    def rec(U,used):
        if not U:
            return True
        i = min((v for v in range(len(A)) if U>>v&1),
                key=lambda v:(avail[v].bit_count(), -(A[v]&U).bit_count()))
        opts = avail[i] & ((1<<min(4,used+1))-1)
        U ^= 1<<i
        while opts:
            bit = opts & -opts
            opts ^= bit
            q = A[i]&U
            changed = []
            while q:
                b = q & -q
                q ^= b
                j = b.bit_length()-1
                if avail[j] & bit:
                    changed.append(j)
                    avail[j] ^= bit
            if rec(U,max(used,bit.bit_length())):
                return True
            for j in changed:
                avail[j] |= bit
        return False
    return rec(live,0)

def planar_core(A,U):
    vs = [v for v in range(len(A)) if U>>v&1]
    G = nx.Graph()
    G.add_nodes_from(vs)
    G.add_edges_from((a,b) for a,b in combinations(vs,2) if A[a]>>b&1)
    return nx.check_planarity(G)[0]

F = ((0,1,2),(0,3,1),(1,3,2),(2,3,0))
level = [(F,rotations(F,4))]
known = {4:1,5:1,6:2,7:5,8:14,9:50,10:233,11:1249}
for n in range(4,12):
    assert len(level) == known[n]
    h, profile = Counter(), Counter()
    examples = {}
    for F,R in level:
        # Deleting each possible apex covers every triangulated disk with
        # simple boundary: conversely cone its boundary to recover the sphere.
        for apex in range(n):
            N = [tuple(y for y in p if y!=apex) if x!=apex else ()
                 for x,p in enumerate(R)]
            H = [0]*n
            for p in N:
                if len(p) in (2,3):
                    clique(H,p)
            for x,S in enumerate(N):
                if len(S) not in (4,5):
                    continue
                good = small = pl = 0
                for T in combinations(S,3):
                    A = H.copy()
                    clique(A,T)
                    U = core4(A)
                    if not U:
                        small += 1
                        good += 1
                    else:
                        p = planar_core(A,U)
                        c = colorable(A,U)
                        assert not p or c
                        pl += p
                        good += c
                        if not p:
                            examples.setdefault("nonplanar_4core",
                                                (apex,x,T,F))
                        if not c:
                            examples.setdefault("impossible_triple",
                                                (apex,x,T,F))
                h["targets",len(S)] += 1
                h["triples_peel_to_empty"] += small
                h["triples_nonempty_planar_4core"] += pl
                h["triples_nonplanar_4core"] += len(list(combinations(S,3)))-small-pl
                if not small:
                    h["targets_no_empty_core"] += 1
                if not small+pl:
                    h["targets_no_planar_core"] += 1
                if not good:
                    examples.setdefault("BLOCKED",(apex,x,F))
                    h["BLOCKED"] += 1
                profile[len(S),good] += 1
    print("disk order",n-1,"sphere reps",len(level),"counts",dict(h),
          "targets by (degree,#SAT triples)",dict(sorted(profile.items())),
          "first examples",examples,flush=True)
    if n<11:
        level = grow(level,n)
```
