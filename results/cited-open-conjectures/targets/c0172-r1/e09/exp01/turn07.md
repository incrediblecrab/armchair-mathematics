```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from time import monotonic
from pysat.solvers import Minisat22

# Exhaust all small induced untouched cores H that are triangulated disks,
# with no order bound on the surrounding marked graph. For every ear of H,
# select one exterior neighbor (use a dummy if there is none). A sufficient
# certificate is to meet every degree >=3 demand inside H and give each
# ear two differently colored neighbors avoiding its selected color.
def rotations(F,n):
    succ = [{} for _ in range(n)]
    for a,b,c in F:
        succ[a][b]=c
        succ[b][c]=a
        succ[c][a]=b
    R = []
    for row in succ:
        a = next(iter(row))
        t = [a]
        while row[t[-1]]!=a:
            t.append(row[t[-1]])
        assert len(t)==len(row)
        R.append(tuple(t))
    return R

def signatures(R):
    return [(len(t),tuple(sorted(len(R[v]) for v in t))) for t in R]

def code(R,S,root=None):
    roots = [root] if root is not None else [v for v in range(len(R)) if S[v]==min(S)]
    best = None
    for a in roots:
        key = min(S[b] for b in R[a])
        for b in R[a]:
            if S[b]!=key:
                continue
            for sign in (1,-1):
                order,seen,anchor = [a],{a:0},[b]
                out = []
                for i,v in enumerate(order):
                    row = R[v]
                    j = row.index(anchor[i])
                    out.append(len(row))
                    for _ in row:
                        u = row[j]
                        if u not in seen:
                            seen[u]=len(order)
                            order.append(u)
                            anchor.append(v)
                        out.append(seen[u])
                        j = (j+sign)%len(row)
                sig = bytes(out)
                if best is None or sig<best:
                    best = sig
    return best

def enlarged(corpus,n):
    out = {}
    for F,R in corpus:
        for v,row in enumerate(R):
            keep = [f for f in F if v not in f]
            d = len(row)
            for i,j in combinations(range(d),2):
                G = keep+[(n if i<=t<j else v,row[t],row[(t+1)%d]) for t in range(d)]
                G += [(v,row[i],n),(v,n,row[j])]
                RR = rotations(G,n+1)
                key = code(RR,signatures(RR))
                if key not in out:
                    out[key] = (G,RR)
    return list(out.values())

@lru_cache(None)
def profiles(k,maxcolors):
    if k==0:
        return ((),)
    return tuple(w+(c,) for w in profiles(k-1,maxcolors)
                 for c in range(min(maxcolors,max(w,default=-1)+2)))

@lru_cache(None)
def topologies(k):
    # Repeated selected exterior neighbors cannot interleave: a vertex
    # incident to two ears is in the outer face of H (unless H is K3,
    # for which there are not four ears to interleave).
    return tuple(w for w in profiles(k,k) if not any(
        w[a]==w[c] and w[b]==w[d] and w[a]!=w[b]
        for a,b,c,d in combinations(range(k),4)))

def classify(N,ears):
    def x(v,c):
        return 1+4*v+c
    cnf = []
    for v,ns in N.items():
        cnf.append([x(v,c) for c in range(4)])
        cnf.extend([-x(v,a),-x(v,b)] for a,b in combinations(range(4),2))
        d = min(3,len(ns))
        for S in combinations(range(4),d-1):
            cnf.append([x(u,c) for u in ns for c in range(4) if c not in S])
    bad = []
    W = profiles(len(ears),4)
    with Minisat22(bootstrap_with=cnf) as s:
        for w in W:
            if not s.solve(assumptions=[-x(u,c) for e,c in zip(ears,w) for u in N[e]]):
                bad.append(w)
                continue
            pos = set(s.get_model())
            col = {v:next(c for c in range(4) if x(v,c) in pos) for v in N}
            assert all(len({col[u] for u in ns})>=min(3,len(ns)) for ns in N.values())
            assert all(c not in {col[u] for u in N[e]} for e,c in zip(ears,w))
    z = Counter(cores=1,profiles=len(W),rejected_profiles=len(bad))
    if not bad:
        z["arbitrary_colors"] += 1
        return z,None
    if all(len(set(w))==4 for w in bad):
        # Contract the connected U to a hub and 4-color the exterior.
        z["hub_only"] += 1
        return z,None
    pairs = list(combinations(range(len(ears)),2))
    example = None
    for t in topologies(len(ears)):
        B = [w for w in bad if all(t[i]!=t[j] or w[i]==w[j] for i,j in pairs)]
        if not B or all(len(set(w))==4 for w in B):
            z["topology_free_or_hub"] += 1
        elif any(t[i]!=t[j] and all(w[i]==w[j] for w in B) for i,j in pairs):
            # Add this single inequality by routing an edge along the
            # two selected spokes and a path inside U, then delete U.
            z["topology_one_edge"] += 1
        else:
            z["unsettled_topologies"] += 1
            if example is None:
                example = (t,B)
    z["unsettled_cores" if example else "topology_suffices"] += 1
    return z,example

F = [(0,1,2),(0,3,1),(0,2,3),(1,3,2)]
corpus = [(F,rotations(F,4))]
known = {4:1,5:1,6:2,7:5,8:14,9:50,10:233,11:1249,12:7595}
total = Counter()
start = monotonic()
for n in range(4,12):
    assert len(corpus)==known[n]
    counts,by_ears,first = Counter(),Counter(),None
    for F,R in corpus:
        S = signatures(R)
        used = set()
        for apex,rim in enumerate(R):
            sig = code(R,S,apex)
            if sig in used:
                continue
            used.add(sig)
            N = {v:tuple(u for u in ns if u!=apex) for v,ns in enumerate(R) if v!=apex}
            ears = tuple(v for v in rim if len(N[v])==2)
            assert set(ears)=={v for v in N if len(N[v])==2}
            z,ex = classify(N,ears)
            counts.update(z)
            by_ears[len(ears)] += 1
            if ex and first is None:
                first = dict(faces=[f for f in F if apex not in f],rim=rim,ears=ears,
                             identification_and_compatible_bad_profiles=ex)
    total.update(counts)
    print("ORDER",n-1,"SPHERES",len(corpus),"CORE_COUNTS",dict(counts),
          "BY_EARS",sorted(by_ears.items()),"FIRST_UNSETTLED",first,flush=True)
    if n==11 or monotonic()-start>145:
        break
    corpus = enlarged(corpus,n)
print("TOTAL",dict(total))
```
