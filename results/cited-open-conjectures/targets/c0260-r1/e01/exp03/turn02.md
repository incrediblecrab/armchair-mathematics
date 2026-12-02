```python
import ctypes
import os
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from itertools import combinations, permutations
from pathlib import Path

import networkx as nx
from pysat.solvers import Solver

# Enumerate all perfect matchings; early rejection is allowed only after
# exhibiting a complementary 2-factor of oddness < 4.
src = r"""
#include <algorithm>
#include <cstdint>
#include <utility>
using U = uint64_t;
static U a[44];
static int mate[44], best, npm, nbest;
static int ix(U x) { return __builtin_ctzll(x); }
static U bit(int i) { return U(1) << i; }
static void visit(U mask) {
    if (!mask) {
        ++npm;
        U left = bit(44)-1;
        int odd = 0;
        while (left) {
            int s=ix(left), v=s, prev=mate[s], len=0;
            do {
                left ^= bit(v);
                int w=ix(a[v] & ~bit(mate[v]) & ~bit(prev));
                prev=v; v=w; ++len;
            } while (v!=s);
            odd += len&1;
        }
        if (odd<best) { best=odd; nbest=0; }
        if (odd==best) ++nbest;
        return;
    }
    int v=-1, d=4;
    U opts=0;
    for (U z=mask; z; z&=z-1) {
        int i=ix(z); U t=a[i]&mask;
        int k=__builtin_popcountll(t);
        if (k<d) { v=i; opts=t; d=k; if(k<=1) break; }
    }
    for (; opts && best>=4; opts&=opts-1) {
        int w=ix(opts); mate[v]=w; mate[w]=v;
        visit(mask ^ bit(v) ^ bit(w));
    }
}
static bool cyclic4() {
    int par[44], ord[44], n=1;
    std::fill(par,par+44,-1); par[0]=0; ord[0]=0;
    for(int k=0;k<n;++k) {
        int u=ord[k];
        for(U z=a[u];z;z&=z-1) {
            int v=ix(z);
            if(par[v]<0) { par[v]=u; ord[n++]=v; }
        }
    }
    if(n!=44) return false;
    unsigned sig[66], delta[44]={}, q=1;
    U ends[66]; int m=0;
    for(int u=0;u<44;++u) for(U z=a[u];z;z&=z-1) {
        int v=ix(z);
        if(v<=u || par[u]==v || par[v]==u) continue;
        sig[m]=q; ends[m++]=bit(u)|bit(v);
        delta[u]^=q; delta[v]^=q; q<<=1;
    }
    for(int i=43;i>0;--i) {
        int u=ord[i],v=par[u]; sig[m]=delta[u]; ends[m++]=bit(u)|bit(v);
        delta[v]^=delta[u];
    }
    std::pair<unsigned,int> tab[66];
    for(int i=0;i<66;++i) tab[i]={sig[i],i};
    std::sort(tab,tab+66);
    if(!tab[0].first) return false;
    for(int i=1;i<66;++i) if(tab[i].first==tab[i-1].first) return false;
    for(int i=0;i<66;++i) for(int j=0;j<i;++j) {
        unsigned x=sig[i]^sig[j];
        auto p=std::lower_bound(tab,tab+66,std::make_pair(x,-1));
        if(p!=tab+66 && p->first==x && !(ends[i]&ends[j]&ends[p->second])) return false;
    }
    return true;
}
extern "C" int member(const U *adj, int *out) {
    std::copy(adj,adj+44,a);
    for(int u=0;u<44;++u) for(U z=a[u];z;z&=z-1)
        if(a[u]&a[ix(z)]) return 0; // triangle has a cyclic 3-cut
    best=45; npm=0; nbest=0; visit(bit(44)-1);
    if(best!=4 || !cyclic4()) return 0;
    out[0]=npm; out[1]=nbest;
    return 1;
}
"""
td = tempfile.TemporaryDirectory()
cc = Path(td.name)/"test.cpp"
so = Path(td.name)/"test.so"
cc.write_text(src)
subprocess.run(["c++","-std=c++17","-O3","-march=native","-shared","-fPIC",
                str(cc),"-o",str(so)],check=True)
fn=ctypes.CDLL(str(so)).member
U=ctypes.c_uint64
arr=U*44
out=(ctypes.c_int*2)()
fn.argtypes=[ctypes.POINTER(U),ctypes.POINTER(ctypes.c_int)]
fn.restype=ctypes.c_int

words0=[
    [[3,0],[4,2],[7,9],[5,6],[],[1,8]],
    [[5,3],[2,7],[9,0],[6,4,8],[1],[]],
    [[6,1],[7,4],[9,3],[8,5,2],[],[0]],
    [[6,4],[9,5],[1,7],[3,0],[2],[8]],
    [[0,4],[2,5,9,1],[7,3],[8,6],[],[]]]
P=nx.petersen_graph()
pv=sorted(set(P)-{0,1})
pt=[pv.index(v) for v in sorted(set(P[0])-{1})+sorted(set(P[1])-{0})]
def root(words):
    G=nx.empty_graph(44)
    for k in range(5):
        G.add_edges_from((4+8*k+pv.index(u),4+8*k+pv.index(v))
                         for u,v in P.edges if u in pv and v in pv)
    for (u,v),word in zip([(0,0),(1,1),(2,2),(3,3),(0,1),(2,3)],words):
        for t in word:
            b=4+8*(t//2); h=2*(t%2)
            G.add_edge(u,b+pt[h]); u=b+pt[h+1]
        G.add_edge(u,v)
    return G

def packing(G):
    E=sorted(tuple(sorted(e)) for e in G.edges)
    m=len(E)
    xs=lambda i:list(range(4*i+1,4*i+5))
    bit=lambda u:4*m+1+u
    F=[[bit(0)]]
    for i,(u,v) in enumerate(E):
        x=xs(i)
        F.extend([[-p,-q] for p,q in combinations(x,2)])
        F.extend([x+[bit(u),bit(v)],x+[-bit(u),-bit(v)]])
        for j,(s,t) in enumerate(E[:i]):
            if any(a==b or G.has_edge(a,b) for a in (u,v) for b in (s,t)):
                F.extend([[-p,-q] for p,q in zip(x,xs(j))])
    for u in G:
        F.append([p for i,e in enumerate(E) if u in e for p in xs(i)])
    with Solver(name="g4",bootstrap_with=F) as solver:
        if not solver.solve():
            print("UNSAT REQUIRES PROOF",nx.to_graph6_bytes(G,header=False).strip(),flush=True)
            raise RuntimeError("retain candidate for proof checking")
        pos={p for p in solver.get_model() if p>0}
    c={e:k+2 for i,e in enumerate(E) for k,p in enumerate(xs(i)) if p in pos}
    R=nx.Graph(); R.add_edges_from(e for e in E if e not in c)
    assert max(dict(R.degree()).values(),default=0)<=2 and nx.is_bipartite(R)
    for e,k in nx.bipartite.color(nx.line_graph(R)).items():
        c[tuple(sorted(e))]=k
    L=nx.line_graph(G)
    distances=dict(nx.all_pairs_shortest_path_length(L))
    key={tuple(sorted(e)):e for e in L}
    assert set(c)==set(E) and all(0<=v<=5 for v in c.values())
    assert all(c[e]!=c[f] or distances[key[e]][key[f]] >= 2+(c[e]>=2)
               for e,f in combinations(E,2))
    return "".join(str(c[e]) for e in E)

def mask(G):
    return [sum(1<<w for w in G[v]) for v in range(44)]
def edgelist(a):
    return [(u,v) for u in range(44) for v in range(u+1,44) if a[u]>>v&1]

members=[]; buckets=defaultdict(list); tally=Counter()
def offer(a,recipe):
    tally["tested"]+=1
    if not fn(arr(*a),out):
        return
    tally["qualifying_labelings"]+=1
    counts=tuple(out)
    G=nx.empty_graph(44); G.add_edges_from(edgelist(a))
    labels={v:tuple(sorted(Counter(ds.values()).items()))
            for v,ds in nx.all_pairs_shortest_path_length(G)}
    nx.set_node_attributes(G,labels,"shells")
    k=(counts,tuple(sorted(labels.values())))
    for H in buckets[k]:
        if nx.is_isomorphic(G,H,node_match=lambda x,y:x["shells"]==y["shells"]):
            return
    cert=packing(G)
    buckets[k].append(G)
    i=len(members); members.append((G,a))
    print("SAT",i,"recipe",recipe,"perfect matchings / minimizers",counts,
          "colors[lex edges]",cert,flush=True)

def fourcuts(G,E):
    ix={e:i for i,e in enumerate(E)}; sig=[0]*len(E)
    for j,C in enumerate(nx.cycle_basis(G)):
        for u,v in zip(C,C[1:]+C[:1]):
            sig[ix[tuple(sorted((u,v)))]] |= 1<<j
    groups=defaultdict(list); cuts=set()
    for i,j in combinations(range(len(E)),2):
        s=sig[i]^sig[j]
        for k,l in groups[s]:
            if len({i,j,k,l})==4:
                cuts.add(tuple(sorted((i,j,k,l))))
        groups[s].append((i,j))
    for ids in sorted(cuts):
        cut=[E[i] for i in ids]
        H=G.copy(); H.remove_edges_from(cut)
        A=nx.node_connected_component(H,cut[0][0])
        if min(len(A),44-len(A))<=2: continue
        yield [(u,v) if u in A else (v,u) for u,v in cut]

def change(a,old,new):
    b=a.copy()
    for u,v in old:
        b[u]^=1<<v; b[v]^=1<<u
    for u,v in new:
        if u==v or b[u]>>v&1: return None
        b[u]|=1<<v; b[v]|=1<<u
    return b

start=time.monotonic()
for i,w in enumerate(words0):
    offer(mask(root(w)),("seed",i))
i=0
while i<len(members) and len(members)<31 and time.monotonic()-start<263:
    G,a=members[i]; E=edgelist(a)
    for cut in fourcuts(G,E):
        for perm in permutations(range(4)):
            new=[(cut[j][0],cut[h][1]) for j,h in enumerate(perm)]
            b=change(a,cut,new)
            if b is not None and b!=a:
                offer(b,(i,"cut",cut,perm))
            if len(members)>=31: break
        if len(members)>=31: break
    if len(members)<31:
        for (u,v),(s,t) in combinations(E,2):
            if len({u,v,s,t})<4: continue
            for new in [[(u,s),(v,t)],[(u,t),(v,s)]]:
                b=change(a,[(u,v),(s,t)],new)
                if b is not None: offer(b,(i,"delete",[(u,v),(s,t)],"add",new))
            if len(members)>=31: break
    print("expanded",i,"members",len(members),"elapsed",round(time.monotonic()-start,1),flush=True)
    i+=1
print("distinct verified SAT members",len(members),"expanded",i,"counts",dict(tally))
```
