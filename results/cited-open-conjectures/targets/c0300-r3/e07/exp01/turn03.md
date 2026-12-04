```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from time import monotonic
import base64, zlib
import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Solver

# Close the bridge case. If deleting a bridge uv costs one unit of
# alpha when the bridge is restored, u and v are compulsory on their
# respective sides. Deleting both then leaves alpha=11 on 30 vertices,
# impossible by HT. Thus the sides have additive alpha and are tight.
# A disconnected 29-residual implies a bridge: each residual component
# has slack 8*alpha-3*n <= 1, so deletion of <=2 sites preserves alpha.
# The two leaves must hit every maximum set of one component, needing
# >=3 distinct sites there; only one attachment remains elsewhere.

def B():
    g = nx.cycle_graph(8)
    g.add_edges_from([(0,4),(3,7)])
    return g

def adj(g):
    return tuple(sum(1 << w for w in g[v]) for v in range(len(g)))

def asgraph(A):
    g = nx.empty_graph(len(A))
    g.add_edges_from((i,j) for i in range(len(A)) for j in range(i) if A[i] >> j & 1)
    return g

def toggle(A,i,j):
    b = list(A)
    b[i] ^= 1 << j
    b[j] ^= 1 << i
    return tuple(b)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def g6(g):
    return nx.to_graph6_bytes(g,header=False).strip().decode()

def pack(gs):
    return base64.b85encode(zlib.compress("\n".join(map(g6,gs)).encode(),9)).decode()

def oracle(A):
    @lru_cache(None)
    def best(s):
        if not s:
            return 0
        b = s & -s
        i = b.bit_length()-1
        t = s ^ b
        take = b | best(t & ~A[i])
        if not (t & A[i]):
            return take
        leave = best(t)
        return take if take.bit_count() >= leave.bit_count() else leave
    return best

def legalpairs(A, pool):
    for i,j in combinations([v for v in pool if A[v].bit_count()<3],2):
        if not (A[i] >> j & 1 or A[i] & A[j]):
            yield i,j

class Types:
    def __init__(self):
        self.list = []
        self.buckets = defaultdict(list)
        self.seen = set()
    def insert(self,A):
        if A in self.seen:
            return False
        self.seen.add(A)
        g = asgraph(A)
        k = nx.weisfeiler_lehman_graph_hash(g,iterations=5)
        bucket = self.buckets[k]
        if any(nx.is_isomorphic(g,h) for h in bucket):
            return False
        if not nx.check_planarity(g)[0]:
            return False
        bucket.append(g)
        self.list.append(g)
        return True

def small_catalog(n,seeds,target):
    # The supplied census gives an independent stopping count. A host
    # is only inserted after exact alpha and admissibility checks.
    bank = Types()
    cap = 3*n//8
    whole = (1<<n)-1
    for g in seeds:
        A = adj(g)
        assert len(A)==n and oracle(A)(whole).bit_count()==cap
        assert max(map(int.bit_count,A))<=3 and not any(nx.triangles(g).values())
        bank.insert(A)
    start = monotonic()
    for radius in (1,2,3):
        at = 0
        while at < len(bank.list) and len(bank.list)<target and monotonic()-start<115:
            g = bank.list[at]
            at += 1
            A = adj(g)
            for i,j in legalpairs(A,range(n)):
                bank.insert(toggle(A,i,j))
            if len(bank.list)>=target:
                break
            for cut in combinations(g.edges(),radius):
                H = A
                for i,j in cut:
                    H = toggle(H,i,j)
                def repair(H,left):
                    if len(bank.list)>=target:
                        return
                    if sum(max(0,2-x.bit_count()) for x in H)>2*left:
                        return
                    f = oracle(H)
                    bad = 0
                    for i,j in cut:
                        if H[i] >> j & 1:
                            continue
                        ij = (1<<i)|(1<<j)
                        s = f(whole & ~(H[i]|H[j]|ij)) | ij
                        if s.bit_count()>cap:
                            bad = s
                            break
                    f.cache_clear()
                    if not bad:
                        bank.insert(H)
                    elif left:
                        for i,j in legalpairs(H,bits(bad)):
                            repair(toggle(H,i,j),left-1)
                repair(H,radius)
                if len(bank.list)>=target or monotonic()-start>=115:
                    break
        if len(bank.list)>=target or monotonic()-start>=115:
            break
    print("order",n,"total recovered",len(bank.list),"of",target,"connected degrees-2 histogram",
          sorted(Counter(sum(d==2 for _,d in g.degree()) for g in bank.list if nx.is_connected(g)).items()),
          flush=True)
    return bank.list

gp = nx.Graph()
gp.add_nodes_from(range(16))
for i in range(8):
    gp.add_edges_from([(i,(i+1)%8),(i,8+i),(8+i,8+(i+2)%8)])
c16 = small_catalog(16,[nx.disjoint_union(B(),B()),gp,
                       nx.from_graph6_bytes(b"OqMB?KO?G@?A?B?@?AO?B")],7)
seeds24 = [nx.disjoint_union(h,B()) for h in c16]
seeds24.append(nx.from_graph6_bytes(b"W`GO[@_?Y??@CA?@??[?G??CGO?A?O??KC?_?_?O?AO???F"))
c24 = small_catalog(24,seeds24,23)
conn = {8:[B()],16:[g for g in c16 if nx.is_connected(g)],
        24:[g for g in c24 if nx.is_connected(g)]}
for n in (16,24):
    print("connected catalog",n,pack(conn[n]),flush=True)

def maximal(A):
    for u,v in legalpairs(A,range(len(A))):
        if nx.check_planarity(asgraph(toggle(A,u,v)))[0]:
            return False
    return True

def rooted_orbits(g):
    ports = {v for v in g if g.degree(v)<3}
    reps = []
    gm = nx.algorithms.isomorphism.GraphMatcher(g,g)
    autos = list(gm.isomorphisms_iter())
    while ports:
        v = min(ports)
        reps.append(v)
        ports -= {p[v] for p in autos}
    return reps

def color8(g):
    n = len(g)
    top = 8*n
    cnf = []
    for v in range(n):
        card = CardEnc.equals(list(range(8*v+1,8*v+9)),3,top_id=top)
        cnf.extend(card.clauses)
        top = card.nv
    for u,v in g.edges():
        cnf.extend([-(8*u+c),-(8*v+c)] for c in range(1,9))
    u,v = next(iter(g.edges()))
    cnf.extend([[8*u+c] for c in (1,2,3)])
    cnf.extend([[8*v+c] for c in (4,5,6)])
    with Solver(name="g3",bootstrap_with=cnf) as s:
        assert s.solve(),g6(g)
        pos = set(x for x in s.get_model() if x>0)
    colors = [sum(1<<j for j in range(8) if 8*i+j+1 in pos) for i in range(n)]
    assert all(c.bit_count()==3 for c in colors)
    assert all(not(colors[u]&colors[v]) for u,v in g.edges())
    return colors

# Internal addability away from the join port cannot be repaired by the
# bridge. Filter rooted sides before forming their Cartesian product.
sides = {}
for n in conn:
    sides[n] = []
    for g in conn[n]:
        A = adj(g)
        for u in rooted_orbits(g):
            pool = [v for v in range(n) if v!=u or A[u].bit_count()<2]
            if not any(nx.check_planarity(asgraph(toggle(A,i,j)))[0] for i,j in legalpairs(A,pool)):
                sides[n].append((g,u))

from itertools import permutations
perms = list(permutations(range(8)))
color_cache = {}
bridge = Types()
out = Counter()
example = None
for n,m in [(8,24),(16,16)]:
    for g,u in sides[n]:
        for h,v in sides[m]:
            s = nx.disjoint_union(g,h)
            s.add_edge(u,n+v)
            A = adj(s)
            if not maximal(A) or not bridge.insert(A):
                continue
            assert nx.is_connected(s) and nx.check_planarity(s)[0] and not any(nx.triangles(s).values())
            assert oracle(A)((1<<32)-1).bit_count()==12
            for z in [g,h]:
                if id(z) not in color_cache:
                    color_cache[id(z)] = color8(z)
            cg,ch = color_cache[id(g)],color_cache[id(h)]
            p = next(p for p in perms if all(not(cg[u] >> p[j] & 1) for j in bits(ch[v])))
            c = cg + [sum(1<<p[j] for j in bits(y)) for y in ch]
            masks = [sum(1<<i for i in range(32) if c[i] >> j & 1) for j in range(8)]
            assert all(y.bit_count()==12 and all(not(A[i]&y) for i in bits(y)) for y in masks)
            assert all(sum(y>>i&1 for y in masks)==3 for i in range(32))
            # The eight columns solve the rational balance LP. For every
            # six-mark T their intersection sizes sum to 18, not <=16.
            out[n,m,s.number_of_edges()]+=1
            if example is None:
                example = g6(s),[f"{y:08x}" for y in masks]
print("edge-maximal hosts with a bridge, by (first split, second split, edges)",dict(out))
print("total with exact balance",len(bridge.list),"bridge census complete relative to supplied counts",
      len(c16)==7 and len(c24)==23,"example graph6 and eight masks",example)
```
