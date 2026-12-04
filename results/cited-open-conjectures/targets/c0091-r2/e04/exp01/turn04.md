```python
from collections import Counter
from ctypes import CDLL, POINTER, c_int, c_uint
from itertools import combinations, permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, subprocess, zlib
import networkx as nx
from pysat.solvers import Solver

# Recover the remaining order-16 seed locally. The native helper buckets by
# rooted BFS signatures, but discards a graph only after an exact isomorphism.
src = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <unordered_map>
#include <vector>
using namespace std;
using U = unsigned;
using K = uint64_t;
struct Graph {
    array<U,16> a{};
    array<K,16> h{};
};
static unordered_map<K,vector<Graph>> tables[17];
static int pc(U x) { return __builtin_popcount(x); }
static int ix(U x) { return __builtin_ctz(x); }
static K mix(K h,K x) { return (h^x)*1099511628211ULL; }

static bool iso(const Graph& a,const Graph& b,int n,U left,array<U,16> d) {
    if (!left) return true;
    int v=-1, best=17;
    for (U z=left;z;z&=z-1) {
        int i=ix(z), k=pc(d[i]);
        if (!k) return false;
        if (k<best) { best=k; v=i; }
    }
    left ^= 1U<<v;
    for (U z=d[v];z;z&=z-1) {
        int w=ix(z);
        auto e=d;
        for (U t=left;t;t&=t-1) {
            int i=ix(t);
            e[i] &= ~(1U<<w);
            e[i] &= (a.a[v]&(1U<<i)) ? b.a[w] : ~b.a[w];
        }
        if (iso(a,b,n,left,e)) return true;
    }
    return false;
}
extern "C" int fresh(int n,const U* p) {
    Graph g;
    copy(p,p+n,g.a.begin());
    for (int r=0;r<n;r++) {
        U layer=1U<<r, seen=0;
        K h=1469598103934665603ULL;
        while (layer) {
            U next=0;
            int hist[16]={};
            for (U t=layer;t;t&=t-1) {
                U a=g.a[ix(t)];
                ++hist[4*pc(a&seen)+pc(a&layer)];
                next |= a;
            }
            for (int z:hist) h=mix(h,z);
            seen |= layer;
            layer = next & ~seen;
        }
        g.h[r]=h;
    }
    auto ordered=g.h;
    sort(ordered.begin(),ordered.begin()+n);
    K key=0;
    for (int i=0;i<n;i++) key=mix(key,ordered[i]);
    auto& bucket=tables[n][key];
    for (const Graph& b:bucket) {
        array<U,16> d{};
        for (int i=0;i<n;i++) for (int j=0;j<n;j++)
            if (g.h[i]==b.h[j]) d[i] |= 1U<<j;
        if (iso(g,b,n,(1U<<n)-1,d)) return 0;
    }
    bucket.push_back(g);
    return 1;
}
"""
def edges(A):
    return [(u,v) for u,row in enumerate(A)
            for v in range(u+1,len(A)) if row >> v & 1]

def edit(A,n,removed,added):
    B = list(A)+[0]*(n-len(A))
    for u,v in removed:
        B[u] ^= 1<<v
        B[v] ^= 1<<u
    for u,v in added:
        B[u] |= 1<<v
        B[v] |= 1<<u
    return tuple(B)

def port(A):
    p, = [v for v,r in enumerate(A) if r.bit_count()==2]
    return p

def poles(n):
    for A in cub.get(n-1,[]):
        for u,v in edges(A):
            yield edit(A,n,[(u,v)],[(u,n-1),(v,n-1)])
    for A in pol.get(n-2,[]):
        p = port(A)
        a = (A[p] & -A[p]).bit_length()-1
        x,y = n-2,n-1
        yield edit(A,n,[(p,a)],[(a,x),(x,y),(y,p),(p,x)])
    for A in pol.get(n-4,[]):
        x,a,b,p = range(n-4,n)
        yield edit(A,n,[],[(port(A),x),(x,a),(x,b),(a,b),(a,p),(b,p)])

def cubics(n):
    for A in cub[n-2]:
        x,y = n-2,n-1
        for (a,b),(c,d) in combinations(edges(A),2):
            yield edit(A,n,[(a,b),(c,d)],[(a,x),(b,x),(c,y),(d,y),(x,y)])
    for A in cub.get(n-4,[]):
        p,a,b,q = range(n-4,n)
        for u,v in edges(A):
            yield edit(A,n,[(u,v)],[(u,p),(p,a),(p,b),(a,b),(q,a),(q,b),(q,v)])
    for t in range(5,n//2+1,2):
        for A in pol[t]:
            for B in pol[n-t]:
                J = A+tuple(row<<t for row in B)
                yield edit(J,n,[],[(port(A),t+port(B))])

cub,pol = {4:[(14,13,11,7)]},{}
with TemporaryDirectory() as td:
    path = Path(td)
    (path/"iso.cc").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",
                    str(path/"iso.cc"),"-o",str(path/"iso.so")],check=True)
    lib = CDLL(str(path/"iso.so"))
    lib.fresh.argtypes = [c_int, POINTER(c_uint)]
    lib.fresh.restype = c_int
    for n in range(5,17):
        if n%2 and n>11:
            continue
        rowtype = c_uint*n
        out = pol if n%2 else cub
        out[n] = [A for A in (poles(n) if n%2 else cubics(n))
                  if lib.fresh(n,rowtype(*A))]
        print("Generated",n,len(out[n]),flush=True)
assert [len(cub[n]) for n in range(4,17,2)] == [1,2,5,19,85,509,4060]
assert [len(pol[n]) for n in (5,7,9,11)] == [1,4,19,114]

def graph(A):
    G = nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from(edges(A))
    return G

def check(G,c):
    return (len(c)==len(G) and all(c[u]!=c[v] for u,v in G.edges())
            and all(len({c[w] for w in G[v]})==2 for v in G))

pairs = list(combinations(range(4),2))
bad = [(i,i,i) for i in range(4)]+list(permutations(range(4),3))
def x(v,i): return 4*v+i+1
def formula(G):
    C = []
    for v in G:
        C.append([x(v,i) for i in range(4)])
        C.extend([-x(v,i),-x(v,j)] for i,j in pairs)
        a,b,c = sorted(G[v])
        C.extend([-x(a,i),-x(b,j),-x(c,k)] for i,j,k in bad)
    for u,v in sorted(tuple(sorted(e)) for e in G.edges()):
        C.extend([-x(u,i),-x(v,i)] for i in range(4))
    return C+[[x(0,0)],[x(min(G[0]),1)]]

def four(G):
    with Solver(name='g3', bootstrap_with=formula(G)) as S:
        if not S.solve(): return None
        M = set(S.get_model())
    c = [next(i for i in range(4) if x(v,i) in M) for v in range(len(G))]
    assert check(G,c)
    return c

def free(G):
    n = len(G)
    E = {p:i for i,p in enumerate(combinations(range(n),2),1)}
    def e(u,v): return E[min(u,v),max(u,v)]
    C = [[-e(u,v)] for u,v in G.edges()]
    for a,b,c in combinations(range(n),3):
        p,q,r = e(a,b),e(b,c),e(a,c)
        C.extend(([-p,-q,r],[-p,-r,q],[-q,-r,p]))
    for v in G:
        a,b,c = G[v]
        p,q,r = e(a,b),e(b,c),e(a,c)
        C.extend(([p,q,r],[-p,-q],[-p,-r],[-q,-r]))
    with Solver(name='g3', bootstrap_with=C) as S:
        if not S.solve(): return None
        M = set(S.get_model())
    c = [min([v]+[u for u in range(v) if e(u,v) in M]) for v in range(n)]
    assert check(G,c)
    return c

R = []
nb = 0
for A in cub[16]:
    G = graph(A)
    if nx.has_bridges(G): continue
    nb += 1
    if four(G) is None:
        assert free(G) is None
        R.append(G)
print("Bridgeless order-16 bases tested:",nb,"four-rejections:",len(R),flush=True)
assert len(R)==1
G, = R
seed = nx.to_graph6_bytes(G,header=False).strip().decode()
T,D = [],[]
U = nx.utils.UnionFind(G)
for u,v in sorted(tuple(sorted(e)) for e in G.edges()):
    if U[u]==U[v]:
        D.append((u,v))
    else:
        T.append((u,v))
        U.union(u,v)
print("Base graph6:",seed,"tree:",T,"ordered chords:",D,flush=True)
counts = Counter()
for m in range(1,1<<len(D)):
    H = nx.Graph()
    H.add_nodes_from(range(32))
    for (u,v),f in [(e,0) for e in T]+[(e,m>>i&1) for i,e in enumerate(D)]:
        H.add_edges_from(((2*u,2*v+f),(2*u+1,2*v+1-f)))
    assert nx.is_connected(H) and all(d==3 for _,d in H.degree())
    assert not nx.has_bridges(H)  # FFqbG would have exactly one outgoing edge.
    c = four(H)
    if c is not None:
        counts["four"] += 1
        continue
    c = free(H)
    counts["unrestricted UNSAT" if c is None else "HIT"] += 1
    print("Four-reject",seed,"mask",m,"upper witness:",c,flush=True)
    if c is not None:
        with Solver(name="g3",bootstrap_with=formula(H),with_proof=True) as S:
            assert not S.solve()
            proof = "\n".join(S.get_proof()).encode()+b"\n"
        print("DRUP for formula(H), zlib+base85:",
              base64.b85encode(zlib.compress(proof,9)).decode(),flush=True)
        break
print("Remaining base counts:",dict(counts))
```
