```python
import ctypes as ct
import itertools as it
import shutil
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx
from pysat.solvers import Glucose4

start = time.monotonic()
seeds = [
    'k_Iqo?@_G????Q?J?Ao????C@?G????????Q??Ao??J???????@??C?_???????????@G???Ao???Aq?????????@???@?G????????????????Q?????J?????Ao_O?????@?_?????@?_?GO???_O@?????G_',
    'k_Iqo?@AG????Q?J?Ao????C@?G????????Q??Ao??J???????@??C?_???????????@G???Ao???Aq?????????@???@?G????????????????Q?????J?????Ao_O?????@?_?????@?_?K????_O@?????G_',
    'k?gqo?@_G????Q?J?Ao????C@?G????????Q??Ao??J???????@??C?_???????????@G???Ao???Aq?????????@???@?G????????????????Q?????J?????Ao_O????_@?_???C?@?_?A????_O@?????G_',
    'kg`Po?@_G????Q?J?Ao????C@?G????????Q??Ao??J???????@??C?_???????????@G???Ao???Ap?????????@???@?G????????????????Q?????J?????Ao_O?????@?_??C??@?_??????_OGW????G?',
    'kgAQpW??K?_????H?Ao?U?????G@?G????????AO??J???U????????_?@?G????????????AO???Ao???@W_?????????G???C?_????????????????H?????Ao?????UA?_O????C?_O??????OG?_????CC',
]
A = ct.c_uint64 * 44
H = ct.c_int * 45
ALL = (1 << 44) - 1
def masks(g):
    return A(*(sum(1 << u for u in g[v]) for v in range(44)))

# Enumerate perfect matchings. A completed matching contributes the number
# of odd components in its complementary 2-factor. Cut off only on 0 or 2.
source = r'''
#include <stdint.h>
typedef uint64_t U;
#define LO(x) ((x)&-(x))
#define IDX(x) __builtin_ctzll(x)
#define ALL ((((U)1)<<44)-1)
static int visit(const U *adj,U *mate,int *h,U left){
    if (!left){
        U unseen=ALL; int odd=0;
        while(unseen){
            U b=LO(unseen); int n=0;
            while(b){
                int v=IDX(b); unseen^=b; n++;
                U s=adj[v]&unseen&~mate[v]; b=LO(s);
            }
            odd+=n&1;
        }
        h[odd]++; return odd<4;
    }
    U b0=0,ch=0;
    int best=4;
    for(U t=left;t;t&=t-1){
        U b=LO(t),s=adj[IDX(b)]&left;
        int n=__builtin_popcountll(s);
        if(!n)return 0;
        if(n<best){best=n;b0=b;ch=s;if(n==1)break;}
    }
    for(;ch;ch&=ch-1){
        U b=LO(ch); mate[IDX(b0)]=b;mate[IDX(b)]=b0;
        if(visit(adj,mate,h,left^b0^b))return 1;
    }
    return 0;
}
int histogram(const U *adj,int *h){U mate[44];return visit(adj,mate,h,ALL);}
'''
cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
if cc:
    with tempfile.TemporaryDirectory() as td:
        libpath = Path(td)/"factors.so"
        subprocess.run([cc, "-O3", "-shared", "-fPIC", "-x", "c", "-", "-o", str(libpath)],
                       input=source, text=True, check=True)
        lib = ct.CDLL(str(libpath))
    lib.histogram.argtypes = [ct.POINTER(ct.c_uint64), ct.POINTER(ct.c_int)]
    def histogram(adj):
        h = H()
        if lib.histogram(adj,h) or not h[4]:
            return None
        return tuple((i,n) for i,n in enumerate(h) if n)
else:
    def histogram(adj):
        h, mate = Counter(), [0]*44
        def visit(left):
            if not left:
                unseen, odd = ALL, 0
                while unseen:
                    b, n = unseen & -unseen, 0
                    while b:
                        unseen ^= b
                        v = b.bit_length()-1
                        s = adj[v] & unseen & ~mate[v]
                        b = s & -s
                        n += 1
                    odd += n % 2
                h[odd] += 1
                return odd < 4
            scan, best = left, 4
            while scan:
                b = scan & -scan
                scan ^= b
                s = adj[b.bit_length()-1] & left
                n = s.bit_count()
                if not n:
                    return False
                if n < best:
                    best, b0, ch = n, b, s
                    if n == 1: break
            while ch:
                b = ch & -ch
                ch ^= b
                mate[b.bit_length()-1], mate[b0.bit_length()-1] = b0, b
                if visit(left ^ b0 ^ b): return True
            return False
        return None if visit(ALL) or not h[4] else tuple(sorted(h.items()))

def edges(g):
    return sorted(tuple(sorted(e)) for e in g.edges())

def cutdata(g):
    # A set of edges is in the cut space iff it intersects each cycle-basis
    # element evenly. Equal pair XORs therefore enumerate all four-edge cuts.
    if not nx.is_connected(g):
        return None
    es = edges(g)
    ix = {e:i for i,e in enumerate(es)}
    sig = [0]*len(es)
    for k,c in enumerate(nx.cycle_basis(g)):
        for i,v in enumerate(c):
            sig[ix[tuple(sorted((v,c[i-1])))]] |= 1 << k
    lookup = {s:i for i,s in enumerate(sig)}
    if 0 in lookup or len(lookup) != len(es):
        return None
    pairs = defaultdict(list)
    quads = set()
    for i,j in it.combinations(range(len(es)),2):
        s = sig[i]^sig[j]
        if s in lookup and not (set(es[i]) & set(es[j]) & set(es[lookup[s]])):
            return None
        for a,b in pairs[s]:
            q = tuple(sorted((i,j,a,b)))
            if len({v for t in q for v in es[t]}) == 8:
                quads.add(q)
        pairs[s].append((i,j))
    return [[es[t] for t in q] for q in sorted(quads)]

def packing(g):
    es = edges(g)
    ix = {e:i for i,e in enumerate(es)}
    L = nx.Graph()
    L.add_nodes_from(range(66))
    for v in range(44):
        L.add_edges_from(it.combinations([ix[tuple(sorted((v,u)))] for u in g[v]],2))
    d = dict(nx.all_pairs_shortest_path_length(L))
    x = lambda i,k: 1+4*i+k
    cnf = [[-x(i,k),-x(i,l)] for i in L for k,l in it.combinations(range(4),2)]
    cnf += [[-x(i,k),-x(j,k)] for i,j in it.combinations(L,2) if d[i][j]<=2 for k in range(4)]
    cnf += [[x(ix[tuple(sorted((v,u)))],k) for u in g[v] for k in range(4)] for v in g]
    cuts = []
    with Glucose4(bootstrap_with=cnf) as sat:
        while sat.solve():
            model = set(sat.get_model())
            w = [next((k+2 for k in range(4) if x(i,k) in model),-1) for i in L]
            r = nx.Graph()
            r.add_nodes_from(g)
            r.add_edges_from(es[i] for i in L if w[i] < 0)
            assert max(dict(r.degree()).values()) <= 2
            odd = [c for c in nx.cycle_basis(r) if len(c)%2]
            if odd:
                for c in odd:
                    ids = [ix[tuple(sorted((v,c[i-1])))] for i,v in enumerate(c)]
                    cuts.append(ids)
                    clause = [x(i,k) for i in ids for k in range(4)]
                    sat.add_clause(clause)
                    cnf.append(clause)
                continue
            for e,k in nx.bipartite.color(nx.line_graph(r)).items():
                w[ix[tuple(sorted(e))]] = k
            mins = [min((d[i][j] for i,j in it.combinations(L,2) if w[i]==w[j]==k),
                        default=999) for k in range(6)]
            assert set(w) <= set(range(6)) and all(m >= 2+(k>=2) for k,m in enumerate(mins))
            return ''.join(map(str,w)), len(cuts), tuple(mins)
    with Glucose4(bootstrap_with=cnf, with_proof=True) as proofsolver:
        assert not proofsolver.solve()
        import base64, zlib
        proof = '\n'.join(proofsolver.get_proof()).encode()
        print("UNSAT odd cycle edge indices", cuts, "DRUP zlib+base85",
              base64.b85encode(zlib.compress(proof)).decode(), flush=True)
    return 'UNSAT', len(cuts), ()

members, byhist, polepool = [], defaultdict(list), defaultdict(list)
stats = Counter()
def register(g,h,origin):
    if any(nx.is_isomorphic(g,t) for t in byhist[h]):
        return
    qs = cutdata(g)
    if qs is None:
        return
    ordered = nx.Graph()
    ordered.add_nodes_from(range(44))
    ordered.add_edges_from(edges(g))
    code = nx.to_graph6_bytes(ordered,header=False).strip().decode()
    w,n,m = packing(ordered)
    print("M",len(members),origin,repr(code),h,"word",w,"cuts",n,"min",m,flush=True)
    assert w != 'UNSAT'
    members.append((ordered,qs))
    byhist[h].append(ordered)

for j,code in enumerate(seeds):
    g = nx.from_graph6_bytes(code.encode())
    h = histogram(masks(g))
    assert h
    register(g,h,("seed",j))
assert len(members)==5

def splice(p,q,perm):
    a,aa = p
    b,bb = q
    off = len(a)
    g = nx.Graph()
    g.add_nodes_from(range(44))
    g.add_edges_from(a.edges())
    g.add_edges_from((u+off,v+off) for u,v in b.edges())
    g.add_edges_from((aa[i],off+bb[j]) for i,j in enumerate(perm))
    return g

def admitpole(g):
    n = len(g)
    if any(nx.is_isomorphic(g,old) for old,_ in polepool[n]):
        return
    p = nx.convert_node_labels_to_integers(g,ordering="sorted")
    pp = (p, sorted(v for v,d in p.degree() if d==2))
    assert len(pp[1])==4
    polepool[n].append(pp)
    for ii,other in enumerate(polepool[44-n]):
        for perm in it.permutations(range(4)):
            t = splice(pp,other,perm)
            stats["splices"] += 1
            h = histogram(masks(t))
            if h: register(t,h,("splice",n,len(polepool[n])-1,ii,perm))

def harvest(mi):
    g,qs = members[mi]
    for cut in qs:
        t = g.copy()
        t.remove_edges_from(cut)
        parts = list(nx.connected_components(t))
        assert len(parts)==2
        for part in parts:
            admitpole(t.subgraph(part).copy())

def switches(mi):
    g,_ = members[mi]
    adj = masks(g)
    for (a,b),(u,v) in it.combinations(edges(g),2):
        if len({a,b,u,v})<4:
            continue
        for c,d in ((u,v),(v,u)):
            if (adj[a]>>c)&1 or (adj[b]>>d)&1:
                continue
            toggles = ((a,(1<<b)|(1<<c)), (b,(1<<a)|(1<<d)),
                       (c,(1<<d)|(1<<a)), (d,(1<<c)|(1<<b)))
            for i,t in toggles: adj[i] ^= t
            if not (adj[a]&adj[c] or adj[b]&adj[d]):
                stats["switches"] += 1
                h = histogram(adj)
                if h:
                    cand = g.copy()
                    cand.remove_edges_from(((a,b),(c,d)))
                    cand.add_edges_from(((a,c),(b,d)))
                    register(cand,h,("switch",mi,a,b,c,d))
            for i,t in toggles: adj[i] ^= t

hp = sw = 0
while time.monotonic()-start < 245:
    if hp < len(members):
        harvest(hp)
        hp += 1
    elif sw < len(members):
        switches(sw)
        sw += 1
    else:
        break
    if (hp+sw)%8==0:
        print("progress",len(members),hp,sw,dict(stats),round(time.monotonic()-start,1),flush=True)
print("SUMMARY members",len(members),"harvested",hp,"switch neighborhoods",sw,
      "unique 4-poles by order",{n:len(ps) for n,ps in sorted(polepool.items())},
      "counts",dict(stats),flush=True)
```
