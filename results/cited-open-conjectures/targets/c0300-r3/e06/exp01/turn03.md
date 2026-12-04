```python
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import ctypes as C
import json
import shutil
import subprocess
import tempfile

import networkx as nx
from pysat.solvers import Solver

base = Path("tight24-3s5uik01")
assert base.is_dir()
hosts = {}
for n in (8, 16, 24):
    hosts[n] = []
    for cubic in (0, 1):
        for g6, D, cert in json.loads((base / f"cert-{n}-{cubic}.json").read_text()):
            G = nx.from_graph6_bytes(g6.encode())
            assert sum(t for s,t in cert) == D
            assert all(t > 0 and s.bit_count() == 3*n//8 and 0 <= s < 1<<n
                       and not any((s>>u & s>>v) & 1 for u,v in G.edges())
                       for s,t in cert)
            assert all(8*sum(t for s,t in cert if s>>v & 1) == 3*D for v in G)
            hosts[n].append(G)

# Equality in the componentwise HT bound forces each component order to be
# divisible by eight. Check the disconnected cases as well as connected ones.
B, = hosts[8]
family = [("connected", G) for G in hosts[24]]
family += [("16+8", nx.disjoint_union(H,B)) for H in hosts[16]]
family += [("8+8+8", nx.disjoint_union_all([B,B,B]))]

def eight_sets(G):
    def var(v,c):
        return 8*v+c+1
    clauses = []
    for v in G:
        row = [var(v,c) for c in range(8)]
        clauses.extend([-x for x in t] for t in combinations(row,4))
        clauses.extend(list(t) for t in combinations(row,6))
    for u,v in G.edges():
        clauses.extend([[-var(u,c),-var(v,c)] for c in range(8)])
    u,v = next(iter(G.edges()))
    clauses.extend([[var(u,c)] for c in (0,1,2)])
    clauses.extend([[var(v,c)] for c in (3,4,5)])
    with Solver(name="g3", bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        pos = {i for i in solver.get_model() if i>0}
    out = [sum(1<<v for v in G if var(v,c) in pos) for c in range(8)]
    assert all(s.bit_count()==9 and not any((s>>u & s>>v)&1 for u,v in G.edges()) for s in out)
    assert all(sum(s>>v&1 for s in out)==3 for v in G)
    return out

def uniform_stats(G):
    N = [sum(1<<u for u in G[v]) for v in range(len(G))]
    @cache
    def best(p):
        if not p:
            return 0,1
        b=p&-p; q=p^b
        i,c=best(q)
        j,d=best(q & ~N[b.bit_length()-1]); j+=1
        return (i,c) if i>j else (j,d) if j>i else (i,c+d)
    full=(1<<len(G))-1
    k,h=best(full)
    assert k==9
    f=[]
    for v in G:
        j,d=best(full & ~(N[v]|(1<<v)))
        f.append(d if j==8 else 0)
    assert sum(f)==9*h
    return h,min(f),max(f)

counts=Counter()
uniform=Counter()
for kind,G in family:
    cover=eight_sets(G)
    h,lo,hi=uniform_stats(G)
    counts[kind,cover is not None]+=1
    uniform[kind,lo==hi]+=1
    if all(d==3 for _,d in G.degree()) or cover is None:
        print(kind,"graph6",nx.to_graph6_bytes(G,header=False).decode().strip(),
              "nine-sets/min/max vertex occurrences",(h,lo,hi),
              "eight nine-sets (hex, bit v denotes vertex v)",
              None if cover is None else [f"{s:06x}" for s in cover],flush=True)
print("exact eight-set covers:",dict(counts))
print("uniform law on ALL maximum sets balanced:",dict(uniform),flush=True)

# The closed-neighborhood census is an exhaustive sieve for possible tight
# kernels. Independently re-expand every surviving kernel in the missing
# degree classes, including non-simple kernels, over ALL labeled placements.
def suppress(G):
    K=nx.MultiGraph(G)
    for v in sorted(u for u,d in G.degree() if d==2):
        u,w=[y for _,y,_ in K.edges(v,keys=True)]
        K.remove_node(v)
        K.add_edge(u,w)
    K=nx.convert_node_labels_to_integers(K,ordering="sorted")
    assert all(d==3 for _,d in K.degree())
    return K

kernels=[]
for G in hosts[24]:
    if sum(d==2 for _,d in G.degree()) not in (0,2,4):
        continue
    K=suppress(G)
    if not any(nx.is_isomorphic(K,H) for H in kernels):
        kernels.append(K)
print("distinct tight-producing kernels by order:",dict(Counter(map(len,kernels))),flush=True)

src=r'''
#include <cstdint>
#include <algorithm>
using U=uint32_t;
using Sink=void(*)(const U*);
struct Run {
    int n,m,s; const int *e; long long *hist; Sink sink;
    int x[36]={};
    static int alpha(const U *g,U p){
        if(!p)return 0;
        int v=-1,hi=-1;
        for(U q=p;q;q&=q-1){
            int u=__builtin_ctz(q),d=__builtin_popcount(g[u]&p);
            if(d<=1)return 1+alpha(g,p&~(g[u]|(1u<<u)));
            if(d>hi){hi=d;v=u;}
        }
        p&=~(1u<<v);
        return std::max(alpha(g,p),1+alpha(g,p&~g[v]));
    }
    void visit(int left,int start){
        if(left){
            for(int i=start;i<m;i++){++x[i];visit(left-1,i);--x[i];}
            return;
        }
        U g[24]={};int fresh=n;
        auto edge=[&](int a,int b){
            if(a==b || (g[a]&(1u<<b)) || (g[a]&g[b]))return false;
            g[a]|=1u<<b;g[b]|=1u<<a;return true;
        };
        for(int i=0;i<m;i++){
            int a=e[2*i];
            for(int j=0;j<x[i];j++){if(!edge(a,fresh))return;a=fresh++;}
            if(!edge(a,e[2*i+1]))return;
        }
        int k=alpha(g,(1u<<24)-1);hist[k]++;
        if(k==9)sink(g);
    }
};
extern "C" void audit(int n,const int *e,long long *hist,Sink sink){
    Run r{n,3*n/2,24-n,e,hist,sink};r.visit(r.s,0);
}
'''
with tempfile.TemporaryDirectory(prefix="expand-",dir=base) as tmp:
    cpp=Path(tmp)/"audit.cpp"; libpath=Path(tmp)/"audit.so"
    cpp.write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3","-shared","-fPIC",
                    str(cpp),"-o",str(libpath)],check=True)
    lib=C.CDLL(str(libpath.resolve()))
    sinktype=C.CFUNCTYPE(None,C.POINTER(C.c_uint32))
    lib.audit.argtypes=[C.c_int,C.POINTER(C.c_int),C.POINTER(C.c_longlong),sinktype]
    lib.audit.restype=None
    covered=set()
    for i,K in enumerate(kernels):
        E=sorted(tuple(sorted((u,v))) for u,v in K.edges())
        flat=[x for edge in E for x in edge]
        hits=[]
        @sinktype
        def save(p):
            hits.append(tuple(p[j] for j in range(24)))
        hist=(C.c_longlong*25)()
        lib.audit(len(K),(C.c_int*len(flat))(*flat),hist,save)
        matched=set()
        for a in hits:
            G=nx.Graph()
            G.add_nodes_from(range(24))
            G.add_edges_from((u,v) for v,b in enumerate(a) for u in range(v) if b>>u&1)
            ids=[j for j,H in enumerate(hosts[24])
                 if G.number_of_edges()==H.number_of_edges() and nx.is_isomorphic(G,H)]
            assert len(ids)==1
            matched.update(ids)
        covered.update(matched)
        print("kernel",i,"order",len(K),"loops",nx.number_of_selfloops(K),
              "parallel excess",len(E)-len(set(E)),
              "labeled simple triangle-free placements by alpha",
              {k:v for k,v in enumerate(hist) if v},"distinct tight hosts",len(matched),flush=True)
    target={j for j,H in enumerate(hosts[24]) if sum(d==2 for _,d in H.degree()) in (0,2,4)}
    assert covered==target
    print("subdivision cross-check:",len(covered),"of",len(target),"missing connected hosts recovered")
```
