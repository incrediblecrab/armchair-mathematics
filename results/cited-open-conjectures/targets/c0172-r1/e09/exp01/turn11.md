```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
import networkx as nx
from pysat.solvers import Minisat22

# Resolve the five order-five cores left by the arbitrary tip-color test.
# Use the actual cyclic orders and identifications of chosen exterior tips.
# Exterior graphs in different faces of H can be recolored independently.
@lru_cache(None)
def words(k,colors):
    if not k:
        return ((),)
    return tuple(w+(c,) for w in words(k-1,colors)
                 for c in range(min(colors,max(w,default=-1)+2)))

def canon(w):
    names = {}
    return tuple(names.setdefault(v,len(names)) for v in w)

def cycle(w):
    return min(t[i:]+t[:i] for t in (w,w[::-1]) for i in range(len(t)))

def layouts(G,P):
    n = len(G)
    owner = {q:v for v,ps in enumerate(P) for q in ps}
    opts = []
    for v in range(n):
        ns = tuple(G[v])+tuple(n+i for i in P[v])
        # Two tips at the same leaf are interchangeable.
        opts.append((ns,) if len(G[v])==1 else
                    tuple((ns[0],)+t for t in permutations(ns[1:])))
    ans = set()
    for rows in product(*opts):
        R = rows+tuple((owner[q],) for q in range(len(owner)))
        unseen = {(u,v) for u,ns in enumerate(R) for v in ns}
        faces,num = [],0
        while unseen:
            u,v = next(iter(unseen))
            f = []
            while (u,v) in unseen:
                unseen.remove((u,v))
                if v>=n:
                    f.append(v-n)
                ns = R[v]
                u,v = v,ns[(ns.index(u)+1)%len(ns)]
            num += 1
            if f:
                faces.append(cycle(tuple(f)))
        if len(R)-(G.number_of_edges()+len(owner))+num==2:
            ans.add(tuple(sorted(faces)))
    return sorted(ans)

@lru_cache(None)
def partitions(k):
    return tuple(t for t in words(k,k) if not any(
        t[a]==t[c] and t[b]==t[d] and t[a]!=t[b]
        for a,b,c,d in combinations(range(k),4)))

@lru_cache(None)
def dissections(a,b):
    if b==a+1:
        return ((),)
    ans = []
    for k in range(1,b-a):
        for mid in combinations(range(a+1,b),k):
            idx = (a,*mid,b)
            for sub in product(*(dissections(i,j) for i,j in zip(idx,idx[1:]))):
                ans.append((idx,)+sum(sub,()))
    return tuple(ans)

def profile_table(G,P,maxcolors):
    n = len(G)
    K = sum(map(len,P))
    x = lambda v,c: 1+4*v+c
    cnf = []
    for v,ns in G.adjacency():
        cnf.append([x(v,c) for c in range(4)])
        cnf.extend([-x(v,c),-x(v,d)] for c,d in combinations(range(4),2))
        d = min(3,len(ns))
        if d>=2:
            cnf.extend([x(u,c) for u in ns for c in range(4) if c not in S]
                       for S in combinations(range(4),d-1))
    good,bad = [],[]
    with Minisat22(bootstrap_with=cnf) as s:
        for w in words(K,maxcolors):
            if any(len({w[i] for i in t})!=len(t) for t in P):
                continue
            if not s.solve(assumptions=[-x(u,w[i]) for v,ps in enumerate(P)
                                        for i in ps for u in G[v]]):
                bad.append(w)
                continue
            pos = set(s.get_model())
            c = [next(j for j in range(4) if x(v,j) in pos) for v in range(n)]
            assert all(len({c[u] for u in G[v]}|{w[i] for i in ps})>=3
                       for v,ps in enumerate(P))
            good.append(w)
    return good,bad

def compressed(t):
    inds = [i for i in range(len(t)) if t[i]!=t[i-1]]
    return inds or [0]

def options(face,P):
    # Inside a face the distinct stars from public tips induce a noncrossing
    # partition of their occurrences. Each cap must survive the identifications
    # without loops. The two chosen tips at a leaf are always distinct.
    rows = []
    for t in partitions(len(face)):
        ids = dict(zip(face,t))
        if any(len(S)==2 and S[0] in ids and ids[S[0]]==ids[S[1]] for S in P):
            continue
        ii = compressed(t)
        poly = tuple(t[i] for i in ii)
        ds = (((),) if len(ii)<3 else dissections(0,len(ii)-1))
        caps = []
        for d in ds:
            if all(all(poly[f[i-1]]!=poly[v] for i,v in enumerate(f)) for f in d):
                caps.append(d)
        assert caps
        rows.append((t,ii,caps))
    return rows

def analyze(G):
    count = Counter()
    z = 0
    P = []
    for v in G:
        num = max(0,3-len(G[v]))
        P.append(tuple(range(z,z+num)))
        z += num
    _,b3 = profile_table(G,P,3)
    if not b3:
        return Counter(hub_universal=1),None
    good,bad = profile_table(G,P,4)
    first = None
    for faces in layouts(G,P):
        count["layouts"] += 1
        key = lambda w: tuple(canon(w[i] for i in face) for face in faces)
        # A bad joint profile that can be rescued by independent
        # permutations in the different faces is not an obstruction.
        failures = sorted(set(map(key,bad))-set(map(key,good)))
        perface = [options(face,P) for face in faces]
        for topo in product(*perface):
            count["topologies"] += 1
            remain = []
            for B in failures:
                for w,(t,ii,caps) in zip(B,topo):
                    if any(w[i]!=w[j] for i,j in combinations(range(len(t)),2) if t[i]==t[j]):
                        break
                    if any(t[i]!=t[i-1] and w[i]==w[i-1] for i in range(len(t))):
                        break
                else:
                    remain.append(B)
            if not remain:
                count["perimeter"] += 1
                continue
            avoid = {(1<<len(remain))-1}
            for h,(t,ii,caps) in enumerate(topo):
                masks = set()
                for d in caps:
                    mask = 0
                    for j,B in enumerate(remain):
                        w = tuple(B[h][i] for i in ii)
                        if all(all(w[f[i-1]]!=w[v] for i,v in enumerate(f))
                               and len({w[v] for v in f})<=3 for f in d):
                            mask |= 1<<j
                    masks.add(mask)
                avoid = {x&y for x in avoid for y in masks}
                if 0 in avoid:
                    break
            if 0 in avoid:
                count["dissection"] += 1
            else:
                count["unsettled"] += 1
                if first is None:
                    first = dict(edges=sorted(G.edges()),ports=P,face_orders=faces,
                                 identifications=[t for t,_,_ in topo],
                                 surviving_perimeter_failures=remain)
    return count,first

total = Counter()
for G in nx.graph_atlas_g():
    if len(G)!=5 or not nx.is_connected(G) or not nx.check_planarity(G)[0]:
        continue
    c,e = analyze(G)
    total.update(c)
    if not c["hub_universal"]:
        print("CORE",sorted(G.edges()),"RESULTS",dict(c),"FIRST_UNSETTLED",e,flush=True)
print("ORDER_FIVE_TOTAL",dict(total))
```
