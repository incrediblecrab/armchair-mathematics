```python
from guard23_9oonwixq import *
from itertools import product
import networkx as nx
import random

def graph(A):
    G = nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a) if i<j)
    return G

def masks(G):
    G = nx.convert_node_labels_to_integers(G)
    return tuple(sum(1<<j for j in G[i]) for i in G)

def orbit_maps(A):
    G = graph(A)
    return list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())

def image(m,p):
    return sum(1<<p[j] for j in bits(m))

# A: the hard component. X: neighbors of v. Z: *all* other exterior
# vertices. The only assumed absent exterior edges are R-Z and v-Z.
def interval(R,M,q,tab,stage):
    d,r = len(M),len(R)
    offset = r+1
    F = attached(R,M)+[0]*q
    U = F.copy()
    for i,j in combinations(range(d+q),2):
        flags = tab[M[i],M[j]] if j<d and stage else 3
        assert flags
        if flags & 2:
            put(U,offset+i,offset+j)
        if flags==2:
            put(F,offset+i,offset+j)
    if stage==2:
        for i in range(len(F)):
            if F[i].bit_count()>d:
                return None
            if F[i].bit_count()==d:
                for j in list(bits(U[i]&~F[i])):
                    U[j] &= ~(1<<i)
                U[i] = F[i]
        if len(list(comps(U,(1<<len(U))-1)))!=1:
            return None
    return F,U

def outcome(H):
    if not all(H[0]):
        return "stationary"
    if not all(H[-1]):
        return "switch-only"
    return "survives"

ms = [0,85,106,420,1554,2696,3329]
tab = pair_table(R0,ms)
aut = orbit_maps(R0)
perms = {tuple(image(m,p) for m in ms) for p in aut}
def orb(M):
    return {tuple(sorted(t[ms.index(a)] for a in M)) for t in perms}
print("R0 automorphisms/action size",len(aut),len(perms),flush=True)

# Exhaust all maximum-degree-feasible profiles on R0, with arbitrary edges
# among the other exterior vertices, at both target orders.
for n in (22,23):
    for d in range(5,n-12):
        *B,h = branches(R0,ms,tab,d)
        if not B:
            print("n,d,q,R0 profiles after degree propagation",n,d,n-13-d,0)
            continue
        seen = set()
        for M in B:
            if M in seen:
                continue
            orbit = orb(M)
            seen.update(orbit)
            for stage in range(3):
                bounds = interval(R0,M,n-13-d,tab,stage)
                if bounds is None:
                    print("degree/connectivity exclusion",M,stage)
                    continue
                F,U = bounds
                H = Game(F,U).guards()
                print("order/profile/orbit/stage",n,M,len(orbit),stage,
                      "optional edges",sum((a^b).bit_count() for a,b in zip(F,U))//2,
                      outcome(H),"sizes",[(sum(s.bit_count() for s in t),sum(map(bool,t)),t[12].bit_count()) for t in H],
                      flush=True)
                if stage==2 and all(H[-1]) and F==U:
                    T = Game(F).trap((1<<n)-1,3)
                    print("complete survivor",F,"P6",p6(F),"triple placements with escape",sum(bool(T[p]) for p in combinations_with_replacement(range(n),3)),flush=True)

# Try to locate strict switching certificates *before* all the compulsory
# trace-pair edges have been fixed. Every interval here contains the control.
M = (85,)*5+(0,)*5
F0,U0 = interval(R0,M,0,tab,0)
C = attached(R0,M,product(range(5),range(5,10)))
rng = random.Random(261036290)
hist = Counter()
first = None
for rep in range(420):
    F,U = F0.copy(),U0.copy()
    a,b = rng.randrange(101),rng.randrange(101)
    for i,j in combinations(range(13,23),2):
        if C[i]>>j&1:
            if rng.randrange(100)<a:
                put(F,i,j)
        elif rng.randrange(100)<b:
            U[i] &= ~(1<<j)
            U[j] &= ~(1<<i)
    H = Game(F,U).guards()
    result = outcome(H)
    hist[result] += 1
    if first is None and result=="switch-only":
        first = F,U,H
print("control-containing partial intervals",hist,flush=True)
if first:
    print("strict certificate F,U,successive K",*first,sep="\n",flush=True)

# Reconstruct additional labeled residuals, not just degree histograms.
# An induced P6 using the new vertex leaves P5, P4+P1 or P3+P2.
def extensions(A):
    n = len(A)
    G = graph(A)
    ok = np.ones(1<<n,dtype=bool)
    integers = np.arange(1<<n)
    for subset in combinations(range(n),5):
        S = sum(1<<i for i in subset)
        cc = list(comps(A,S))
        if len(cc)>2:
            continue
        endpoints = []
        for c in cc:
            ds = [(i,(A[i]&c).bit_count()) for i in bits(c)]
            if len(ds)>1 and (max(d for i,d in ds)>2 or sum(d==1 for i,d in ds)!=2):
                break
            endpoints.append([i for i,d in ds if d<=1])
        else:
            for p in product(*endpoints):
                ok[(integers&S)==sum(1<<i for i in p)] = False
    ok[0] = False
    aut = orbit_maps(A)
    seen = set()
    for m in map(int,np.flatnonzero(ok)):
        if m not in seen:
            seen.update(image(m,p) for p in aut)
            B = list(A)+[0]
            for j in bits(m):
                put(B,n,j)
            yield tuple(B)

def add_class(groups,A):
    g = graph(A)
    sig = tuple(sorted((g.degree(i),nx.triangles(g,i)) for i in g))
    bucket = groups.setdefault(sig,[])
    if not any(nx.is_isomorphic(g,h) for h,B in bucket):
        bucket.append((g,A))
        return True
    return False

P = masks(nx.petersen_graph())
eleven = {}
if not p6(P):
    for A in extensions(P):
        add_class(eleven,A)
for seed in (R0,masks(nx.icosahedral_graph())):
    for j in range(12):
        G = graph(seed)
        G.remove_node(j)
        A = masks(G)
        if not p6(A):
            add_class(eleven,A)

twelve = {}
total = 0
for group in eleven.values():
    for _,A in group:
        for B in extensions(A):
            total += 1
            if Game(B).trap(4095,2).any():
                add_class(twelve,B)
print("11-seed classes, anchored 12-extensions, distinct hard 12-residuals",
      sum(map(len,eleven.values())),total,sum(map(len,twelve.values())),flush=True)
for group in twelve.values():
    for g,B in group:
        v = viable(B)
        print("hard residual",B,"viable traces",v,flush=True)
```
