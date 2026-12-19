```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations, permutations
from math import lcm
from random import Random
from time import monotonic
import warnings
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

start = monotonic()
N = 9
rng = Random(37583)
warnings.filterwarnings("ignore", message="The hashes produced for graphs without node or edge attributes.*")

# Enumerate connected graphs, then ports with a specified cyclic order.
# Adding a last non-cut vertex generates every connected graph in scope.
levels = defaultdict(list)
for H in nx.graph_atlas_g():
    if len(H) and nx.is_connected(H) and max(dict(H.degree()).values()) <= 3:
        if not any(nx.triangles(H).values()) and nx.check_planarity(H)[0]:
            levels[len(H)].append(H)
for n in range(8, N+1):
    buckets = defaultdict(list)
    for H in levels[n-1]:
        avail = [v for v in H if H.degree(v)<3]
        for d in (1,2,3):
            for T in combinations(avail,d):
                if any(H.has_edge(a,b) for a,b in combinations(T,2)):
                    continue
                J = H.copy()
                J.add_edges_from((n-1,t) for t in T)
                bucket = buckets[nx.weisfeiler_lehman_graph_hash(J)]
                if any(nx.is_isomorphic(J,K) for K in bucket):
                    continue
                bucket.append(J)
                if nx.check_planarity(J)[0]:
                    levels[n].append(J)
print("Connected graph counts:", {n:len(L) for n,L in sorted(levels.items())},flush=True)

def dihedral(k):
    return [tuple((a+s*i)%k for i in range(k)) for s in (1,-1) for a in range(k)]
Dih = {k:dihedral(k) for k in (3,4)}

def canonical_order(P):
    k = len(P)
    j = P.index(min(P))
    return min(tuple(P[(j+s*i)%k] for i in range(k)) for s in (1,-1))

def wheel(H,P):
    # The connected patch must occupy a wheel face touching every rim vertex.
    J = H.copy()
    n,k = len(H),len(P)
    for i,v in enumerate(P):
        J.add_edges_from([(n+i,v),(n+i,n+(i+1)%k),(n+i,n+k)])
    return J

colors = tuple(m for m in range(256) if m.bit_count()==3)
@lru_cache(None)
def options(forbidden):
    return tuple(m for m in colors if not m&forbidden)

def sample_palettes(H):
    n = len(H)
    nb = [tuple(H[v]) for v in range(n)]
    C = [0]*n
    root = max(range(n),key=lambda v:len(nb[v]))
    C[root] = 7
    if nb[root]:
        C[nb[root][0]] = 56
    def fill():
        v0,opts = -1,None
        for v in range(n):
            if C[v]:
                continue
            used = 0
            for u in nb[v]:
                used |= C[u]
            o = options(used)
            if not o:
                return False
            if opts is None or len(o)<len(opts):
                v0,opts = v,o
        if opts is None:
            return True
        for col in opts:
            C[v0] = col
            if fill():
                return True
        C[v0] = 0
        return False
    if not fill():
        return []
    out = []
    for t in range(48):
        assert all(m.bit_count()==3 for m in C) and all(not C[u]&C[v] for u,v in H.edges)
        out.append(tuple(C))
        for _ in range(n):
            if rng.randrange(3):
                v = rng.randrange(n)
                used = 0
                for u in nb[v]:
                    used |= C[u]
                C[v] = rng.choice(options(used))
            else:
                i,j = rng.sample(range(8),2)
                bj = (1<<i)|(1<<j)
                eligible = {v for v in range(n) if (C[v]&bj).bit_count()==1}
                if eligible:
                    v = rng.choice(sorted(eligible))
                    comp = {v}
                    todo = [v]
                    while todo:
                        for u in nb[todo.pop()]:
                            if u in eligible and u not in comp:
                                comp.add(u)
                                todo.append(u)
                    for u in comp:
                        C[u] ^= bj
    return out

patches = {3:[],4:[]}
all_orders, dominated = Counter(), Counter()
def collect(H, portsets, source, saturate):
    H = nx.convert_node_labels_to_integers(H,ordering="sorted")
    autos = list(nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
    seen = set()
    palettes = None
    for Q in portsets:
        k = len(Q)
        for t in permutations(Q):
            P = canonical_order(t)
            if P in seen:
                continue
            seen.update(canonical_order(tuple(f[v] for v in P)) for f in autos)
            J = wheel(H,P)
            if not nx.check_planarity(J)[0]:
                continue
            b = sum(H.degree(v)+(v in P)==3 for v in H)
            all_orders[source,k,b] += 1
            if saturate:
                # A feasible saturated join certifies every spanning subjoin
                # of the same cyclic order, with exactly the same marginals.
                avail = [v for v in H if H.degree(v)+(v in P)<3]
                reducible = False
                for u,v in combinations(avail,2):
                    if H.has_edge(u,v) or not set(H[u]).isdisjoint(H[v]):
                        continue
                    J.add_edge(u,v)
                    ok = nx.check_planarity(J)[0]
                    J.remove_edge(u,v)
                    if ok:
                        reducible = True
                        break
                if reducible:
                    dominated[source,k] += 1
                    continue
            if palettes is None:
                palettes = sample_palettes(H)
            pool = tuple(dict.fromkeys(
                tuple(sorted(sum(((C[v]>>i)&1)<<h for h,v in enumerate(P)) for i in range(8)))
                for C in palettes))
            patches[k].append((H,P,b,pool,source))

for n in range(3,N+1):
    for H in levels[n]:
        free = [v for v in H if H.degree(v)<=2]
        collect(H,[P for k in (3,4) for P in combinations(free,k)],"small",True)
    print("Saturated patches through",n,{k:len(L) for k,L in patches.items()},
          "seconds",round(monotonic()-start,1),flush=True)

B12 = nx.Graph([(0,1),(0,4),(1,6),(2,3),(2,5),(3,7),(4,5),(4,7),(5,6),(6,7),
                (0,8),(8,9),(9,1),(2,10),(10,11),(11,3)])
R = nx.Graph([(0,1)])
for a in (2,8):
    b,u,v,c,d = range(a+1,a+6)
    R.add_edges_from([(a,u),(u,b),(a,v),(v,b),(a,c),(c,d),(d,b),(0,u),(1,v)])
# B8 and its deletions are already covered by the <=9 enumeration.
extra_seen = defaultdict(list)
for G in (B12,R):
    cubic = sorted(v for v in G if G.degree(v)==3)
    free = sorted(set(G)-set(cubic))
    cases = [((),p) for k in (3,4) for p in combinations(free,k)]
    cuts = [(v,) for v in cubic]+[(u,v) for u,v in combinations(cubic,2) if G.has_edge(u,v)]
    cases += [(cut,sorted(set().union(*(G[v] for v in cut))-set(cut))) for cut in cuts]
    for cut,p in cases:
        V = sorted(set(G)-set(cut))
        H = nx.relabel_nodes(G.subgraph(V),dict(zip(V,range(len(V)))),copy=True)
        if not nx.is_connected(H):
            continue
        Q = tuple(V.index(v) for v in p)
        nx.set_node_attributes(H,{v:v in Q for v in H},"port")
        bucket = extra_seen[len(H),len(Q)]
        if any(nx.is_isomorphic(H,J,node_match=lambda a,b:a["port"]==b["port"]) for J in bucket):
            continue
        bucket.append(H)
        collect(H,[Q],"sharp",False)

@lru_cache(maxsize=250000)
def coupled(a,b):
    # Exact transportation LP on unit-mass rows. Integrality makes perfect
    # matching necessary and sufficient for these fixed local distributions.
    choices = [tuple(j for j,t in enumerate(b) if not s&t) for s in a]
    right = [-1]*8
    def augment(i,seen):
        for j in choices[i]:
            if j not in seen:
                seen.add(j)
                if right[j]<0 or augment(right[j],seen):
                    right[j]=i
                    return True
        return False
    for i in sorted(range(8),key=lambda i:len(choices[i])):
        if not augment(i,set()):
            return False
    assert sorted(right)==list(range(8)) and all(not a[i]&b[j] for j,i in enumerate(right))
    return True

@lru_cache(maxsize=40000)
def remap(pool,f):
    mp = [sum(((s>>h)&1)<<j for h,j in enumerate(f)) for s in range(1<<len(f))]
    return tuple(tuple(sorted(mp[s] for s in row)) for row in pool)

def local(A):
    H,P = A[:2]
    sets = [0]
    for v in range(len(H)):
        nb = sum(1<<u for u in H[v])
        sets += [s|(1<<v) for s in sets if not nb&s]
    return [(s,sum(((s>>v)&1)<<h for h,v in enumerate(P))) for s in sets]

def full_lp(A,B,f):
    H,P = A[:2]
    K,Q = B[:2]
    L,T = local(A),local(B)
    la,lb = sorted({a for s,a in L}),sorted({b for s,b in T})
    n,m = len(H),len(K)
    ra,rb = 1+n+m,1+n+m+len(la)
    cols = []
    for side,sets in enumerate((L,T)):
        for s,a in sets:
            rows = ([0] if not side else []) + [
                (1 if not side else 1+n)+v for v in range((n,m)[side]) if (s>>v)&1]
            rows.append(ra+la.index(a) if not side else rb+lb.index(a))
            cols.append([(r,1) for r in rows])
    for i,a in enumerate(la):
        aa = sum(((a>>h)&1)<<j for h,j in enumerate(f))
        for j,b in enumerate(lb):
            if not aa&b:
                cols.append([(ra+i,-1),(rb+j,-1)])
    rhs = [8]+[3]*(n+m)+[0]*(len(la)+len(lb))
    rr,cc,vv = zip(*[(r,j,t) for j,col in enumerate(cols) for r,t in col])
    M = csc_matrix((vv,(rr,cc)),shape=(len(rhs),len(cols)))
    res = linprog(np.zeros(len(cols)),A_eq=M,b_eq=rhs,bounds=(0,None),method="highs-ds")
    if res.status==2:
        G = nx.Graph()
        G.add_nodes_from(range(n+m))
        G.add_edges_from(H.edges)
        G.add_edges_from((n+u,n+v) for u,v in K.edges)
        G.add_edges_from((v,n+Q[f[i]]) for i,v in enumerate(P))
        assert nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
        assert max(dict(G.degree()).values())==3 and sum(d==3 for _,d in G.degree())>=12
        maximal = list(nx.find_cliques(nx.complement(G)))
        V = np.zeros((len(maximal),len(G)),dtype=np.int8)
        for i,I in enumerate(maximal):
            V[i,I] = 1
        dual = linprog(-np.ones(len(G)),A_ub=V,b_ub=np.ones(len(V)),bounds=(0,None),method="highs-ds")
        assert dual.success
        q = [F(float(t)).limit_denominator(10**7) for t in dual.x]
        D = lcm(*(x.denominator for x in q))
        w = [int(x*D) for x in q]
        nb = [sum(1<<u for u in G[v]) for v in range(len(G))]
        @lru_cache(None)
        def mwis(s):
            if not s:
                return 0
            bit = s&-s
            v = bit.bit_length()-1
            return max(mwis(s^bit),w[v]+mwis((s^bit)&~nb[v]))
        best = mwis((1<<len(G))-1)
        assert min(w)>=0 and 8*best<3*sum(w)
        print("STRICT",sorted(G.edges()),"weights",w,"A",best,"W",sum(w),flush=True)
        raise SystemExit
    assert res.success,res.message
    support = np.flatnonzero(res.x>0)
    q = [F(float(res.x[j])).limit_denominator(10**7) for j in support]
    def verify(q):
        lhs = [F(0)]*len(rhs)
        for j,x in zip(support,q):
            for r,t in cols[j]:
                lhs[r]+=t*x
        return min(q)>=0 and lhs==rhs
    if not verify(q):
        import sympy as sp
        x,params = sp.Matrix(M[:,support].toarray()).gauss_jordan_solve(sp.Matrix(rhs))
        assert not len(params)
        q = [F(int(t.p),int(t.q)) for t in x]
        assert verify(q)

def presentations(bybranch,k):
    total = 0
    for b,x in bybranch.items():
        for d,y in bybranch.items():
            if b<d and b+d>=12:
                total += x*y
            if b==d and b+d>=12:
                total += x*(x+1)//2
    return 2*k*total

print("Additional sharp ordered patches:",{k:sum(A[4]=="sharp" for A in arr) for k,arr in patches.items()},
      "discarded by edge addition:",dict(dominated),flush=True)
for k,arr in patches.items():
    bybranch = Counter()
    for (source,h,b),x in all_orders.items():
        if h==k:
            bybranch[b]+=x
    target = presentations(Counter(A[2] for A in arr),k)
    print("Starting",k,"ports; direct tests",target,"including spanning subjoins",
          presentations(bybranch,k),flush=True)
    stats = Counter()
    for i,A in enumerate(arr):
        mapped = [(f,remap(A[3],f)) for f in Dih[k]]
        for B in arr[i:]:
            if A[2]+B[2]<12:
                continue
            pool = B[3]
            for f,maps in mapped:
                if pool and maps and coupled(maps[0],pool[0]):
                    stats["first profiles"]+=1
                elif any(coupled(a,b) for a in maps for b in pool):
                    stats["other profiles"]+=1
                else:
                    full_lp(A,B,f)
                    stats["unrestricted rational LP"]+=1
        if monotonic()-start>235:
            print("PARTIAL",k,i+1,"/",len(arr),dict(stats),flush=True)
            raise SystemExit
    assert sum(stats.values())==target
    print("COMPLETE",k,"ports",dict(stats),"seconds",round(monotonic()-start,1),flush=True)
```
