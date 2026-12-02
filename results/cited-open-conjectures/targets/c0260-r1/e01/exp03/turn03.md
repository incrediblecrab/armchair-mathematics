```python
import ctypes as ct
import subprocess, tempfile, time
from pathlib import Path
from collections import Counter, defaultdict
from itertools import combinations, permutations
import networkx as nx
from pysat.solvers import Solver

# Recover the 27 previously identified graphs; every further graph is
# independently subjected to the same membership and coloring checks.
words = [
 [[3,0],[4,2],[7,9],[5,6],[],[1,8]],
 [[5,3],[2,7],[9,0],[6,4,8],[1],[]],
 [[6,1],[7,4],[9,3],[8,5,2],[],[0]],
 [[6,4],[9,5],[1,7],[3,0],[2],[8]],
 [[0,4],[2,5,9,1],[7,3],[8,6],[],[]]]
P=nx.petersen_graph()
pv=sorted(set(P)-{0,1})
pt=[pv.index(v) for v in sorted(set(P[0])-{1})+sorted(set(P[1])-{0})]
def seed(w):
    G=nx.empty_graph(44)
    for k in range(5):
        G.add_edges_from((4+8*k+pv.index(u),4+8*k+pv.index(v))
                         for u,v in P.edges if u in pv and v in pv)
    for (u,v),word in zip([(0,0),(1,1),(2,2),(3,3),(0,1),(2,3)],w):
        for t in word:
            b=4+8*(t//2); h=2*(t%2)
            G.add_edge(u,b+pt[h]); u=b+pt[h+1]
        G.add_edge(u,v)
    return G
known=[seed(w) for w in words]
for parent,u,v,s,t in [
 (0,0,7,16,18),(0,2,4,3,39),(0,2,28,36,37),(0,2,28,36,41),
 (0,2,40,32,34),(0,2,40,32,35),(1,2,7,40,42),(1,3,39,22,31),
 (1,22,31,37,38),(1,22,31,43,38),(2,0,8,31,33),(2,2,16,40,43),
 (4,0,23,7,10),(4,2,16,32,34),(5,2,4,3,39),(5,2,28,36,37),
 (5,2,28,36,41),(5,2,40,32,34),(5,2,40,32,35),(15,2,16,40,43),
 (17,2,16,32,34),(19,2,40,32,34)]:
    G=known[parent].copy()
    G.remove_edges_from([(u,v),(s,t)]); G.add_edges_from([(u,s),(v,t)])
    known.append(G)

src=r'''
#include <algorithm>
#include <cstdint>
#include <utility>
using U=uint64_t;
static U a[44], alive, bad[63];
static int ei[44][44],mate[44],best,npm,nmin,mode;
static int ix(U x){return __builtin_ctzll(x);}
static U B(int i){return U(1)<<i;}
static const U ALL=B(44)-1;
static void leaf(){
    U left=alive,cy[22],oc=0,oe=0,all=0;
    int nc=0,o=0;
    while(left){
        int s=ix(left),v=s,p=mate[s],l=0;
        U es=0;
        do{
            left^=B(v);
            int w=ix(a[v]&~B(p)&~B(mate[v]));
            if(mode) es|=B(ei[v][w]);
            p=v;v=w;++l;
        }while(v!=s);
        if(l&1){++o;oc|=B(nc);oe|=es;}
        cy[nc++]=es;all|=es;
    }
    if(!mode){
        ++npm;if(o<best){best=o;nmin=0;} if(o==best)++nmin;
    }else if(o<=4){
        for(int i=0;i<nc;++i){
            bool odd=oc&B(i);
            U z=o==0 ? all : o==2 ? (odd ? all : (oe|cy[i])) : (odd ? oe&~cy[i] : 0);
            for(U t=cy[i];t;t&=t-1)bad[ix(t)]|=z;
        }
    }
}
static void dfs(U m){
    if(!m){leaf();return;}
    int d=4,v=-1; U t=0;
    for(U z=m;z;z&=z-1){
        int w=ix(z);U r=a[w]&m;int k=__builtin_popcountll(r);
        if(k<d){d=k;v=w;t=r;if(k<=1)break;}
    }
    for(;t && (mode || best>=4);t&=t-1){
        int w=ix(t);mate[v]=w;mate[w]=v;dfs(m^B(v)^B(w));
    }
}
static bool cyclic(){
    int par[44],ord[44],n=1;
    std::fill(par,par+44,-1);par[0]=0;ord[0]=0;
    for(int i=0;i<n;++i){int u=ord[i];for(U z=a[u];z;z&=z-1){
        int v=ix(z);if(par[v]<0){par[v]=u;ord[n++]=v;}
    }}
    if(n!=44)return false;
    unsigned sig[66],delta[44]={},q=1;U ends[66];int m=0;
    for(int u=0;u<44;++u)for(U z=a[u];z;z&=z-1){
        int v=ix(z);
        if(v<=u||par[u]==v||par[v]==u)continue;
        sig[m]=q;ends[m++]=B(u)|B(v);delta[u]^=q;delta[v]^=q;q<<=1;
    }
    for(int i=43;i>0;--i){int u=ord[i],v=par[u];sig[m]=delta[u];
        ends[m++]=B(u)|B(v);delta[v]^=delta[u];}
    std::pair<unsigned,int> tab[66];
    for(int i=0;i<66;++i)tab[i]={sig[i],i};
    std::sort(tab,tab+66);
    if(!tab[0].first)return false;
    for(int i=1;i<66;++i)if(tab[i].first==tab[i-1].first)return false;
    for(int i=0;i<66;++i)for(int j=0;j<i;++j){
        unsigned x=sig[i]^sig[j];
        auto p=std::lower_bound(tab,tab+66,std::make_pair(x,-1));
        if(p!=tab+66&&p->first==x&&!(ends[i]&ends[j]&ends[p->second]))return false;
    }
    return true;
}
extern "C" int check(const U *p,int *out){
    std::copy(p,p+44,a);mode=0;alive=ALL;npm=nmin=0;best=45;
    for(int u=0;u<44;++u){
        if(__builtin_popcountll(a[u])!=3 || (a[u]&B(u)))return 0;
        for(U z=a[u];z;z&=z-1)if(a[u]&a[ix(z)])return 0;
    }
    dfs(alive);
    if(best!=4||!cyclic())return 0;
    out[0]=npm;out[1]=nmin;return 1;
}
// On a reduced 42-vertex cubic graph, enumerate its perfect matchings.
// Subdividing edges i,j and joining the subdivision vertices preserves
// every 2-factor through i,j, flipping the parity of their cycles once
// per subdivision. Mark pairs that therefore give oddness below four.
extern "C" void prune(const U *p,int x,int y,U *ans){
    std::copy(p,p+44,a); mode=1;alive=ALL^B(x)^B(y);
    int m=0;for(int u=0;u<44;++u)for(U z=a[u];z;z&=z-1){
        int v=ix(z);if(u<v){ei[u][v]=ei[v][u]=m++;}
    }
    std::fill(bad,bad+63,0);dfs(alive);std::copy(bad,bad+63,ans);
}
'''
tmp=tempfile.TemporaryDirectory()
cc=Path(tmp.name)/"odd.cpp"; so=Path(tmp.name)/"odd.so"
cc.write_text(src)
subprocess.run(["c++","-std=c++17","-O3","-march=native","-shared","-fPIC",str(cc),"-o",str(so)],check=True)
lib=ct.CDLL(str(so)); U=ct.c_uint64; A=U*44; flags=(U*63)(); counts=(ct.c_int*2)()
lib.check.argtypes=[ct.POINTER(U),ct.POINTER(ct.c_int)]
lib.prune.argtypes=[ct.POINTER(U),ct.c_int,ct.c_int,ct.POINTER(U)]
def masks(G): return A(*(sum(1<<w for w in G[v]) for v in range(44)))
def edges(G): return sorted(tuple(sorted(e)) for e in G.edges)

def packing(G):
    E=edges(G);m=len(E);X=lambda i:list(range(4*i+1,4*i+5))
    b=lambda u:4*m+u+1
    F=[[b(0)]]
    for i,(u,v) in enumerate(E):
        z=X(i); F.extend([[-p,-q] for p,q in combinations(z,2)])
        F.extend([z+[b(u),b(v)],z+[-b(u),-b(v)]])
        for j,(s,t) in enumerate(E[:i]):
            if any(a==h or G.has_edge(a,h) for a in (u,v) for h in (s,t)):
                F.extend([[-p,-q] for p,q in zip(z,X(j))])
    for u in G:F.append([p for i,e in enumerate(E) if u in e for p in X(i)])
    with Solver(name='g4',bootstrap_with=F) as solver:
        if not solver.solve():
            print("UNSAT NEEDS CHECKED PROOF",nx.to_graph6_bytes(G,header=False).strip(),flush=True)
            raise RuntimeError("unverified UNSAT")
        sol=set(solver.get_model())
    c={e:k+2 for i,e in enumerate(E) for k,p in enumerate(X(i)) if p in sol}
    R=nx.Graph(); R.add_edges_from(e for e in E if e not in c)
    for e,k in nx.bipartite.color(nx.line_graph(R)).items():c[tuple(sorted(e))]=k
    L=nx.line_graph(G);D=dict(nx.all_pairs_shortest_path_length(L))
    key={tuple(sorted(e)):e for e in L}
    assert set(c)==set(E) and all(0<=v<=5 for v in c.values())
    assert all(c[e]!=c[f] or D[key[e]][key[f]]>=2+(c[e]>=2) for e,f in combinations(E,2))
    return "".join(str(c[e]) for e in E)

graphs=[]; buckets=defaultdict(list); tally=Counter()
def offer(G,source):
    a=masks(G);tally[source]+=1
    if not lib.check(a,counts):return False
    G=nx.Graph(G)
    labels={v:tuple(sorted(Counter(ds.values()).items())) for v,ds in nx.all_pairs_shortest_path_length(G)}
    nx.set_node_attributes(G,labels,"shell")
    k=(tuple(counts),tuple(sorted(labels.values())))
    if any(nx.is_isomorphic(G,H,node_match=lambda a,b:a["shell"]==b["shell"]) for H in buckets[k]):
        return False
    cert=packing(G);buckets[k].append(G);i=len(graphs);graphs.append(G)
    if i>=27:
        H=nx.empty_graph(44); H.add_edges_from(edges(G))
        print("NEW SAT",i,source,"g6",nx.to_graph6_bytes(H,header=False).strip().decode(),
              "PM/min",tuple(counts),"lex colors",cert,flush=True)
    return True
for G in known:assert offer(G,"known")
start=time.monotonic()

# Crossover at all nontrivial cyclic 4-cuts, including between different
# parents. Degree-two vertices mark the four ports without extra labels.
poles=defaultdict(list); polekeys=defaultdict(list)
def extract(G):
    E=edges(G);ix={e:i for i,e in enumerate(E)};sig=[0]*66
    for j,C in enumerate(nx.cycle_basis(G)):
        for u,v in zip(C,C[1:]+C[:1]):sig[ix[tuple(sorted((u,v)))]]|=1<<j
    groups=defaultdict(list);cuts=set()
    for i,j in combinations(range(66),2):
        s=sig[i]^sig[j]
        for k,l in groups[s]:
            if len({i,j,k,l})==4:cuts.add(tuple(sorted((i,j,k,l))))
        groups[s].append((i,j))
    for ids in cuts:
        H=G.copy();H.remove_edges_from(E[i] for i in ids)
        shores=list(nx.connected_components(H))
        if len(shores)!=2 or min(map(len,shores))<=2:continue
        for S in shores:
            T=nx.convert_node_labels_to_integers(H.subgraph(S),ordering="sorted")
            terminals=[v for v,d in T.degree() if d==2]
            if len(terminals)!=4:continue
            k=(len(T),tuple(sorted(tuple(sorted(Counter(ds.values()).items()))
                                   for _,ds in nx.all_pairs_shortest_path_length(T))))
            if not any(nx.is_isomorphic(T,D) for D in polekeys[k]):
                polekeys[k].append(T);poles[len(T)].append((T,terminals))
def cross():
    for G in graphs:extract(G)
    print("available distinct 4-poles by order",{s:len(z) for s,z in sorted(poles.items())},flush=True)
    for s in sorted(poles):
        if s>22:break
        for i,(H,pt) in enumerate(poles[s]):
            for j,(T,qt) in enumerate(poles.get(44-s,[])):
                if s==22 and j<i:continue
                G=nx.empty_graph(44);G.add_edges_from(H.edges)
                G.add_edges_from((s+u,s+v) for u,v in T.edges)
                for perm in permutations(qt):
                    es=list(zip(pt,[s+t for t in perm]))
                    G.add_edges_from(es);offer(G,"crossover");G.remove_edges_from(es)
                    if len(graphs)>=31 or time.monotonic()-start>105:return
cross()
print("after crossover",len(graphs),"time",round(time.monotonic()-start,1),flush=True)

# Delete two adjacent vertices, pair the four exposed neighbors in all
# three ways, and reinsert the two vertices anywhere as adjacent
# subdivisions. This can move a whole local obstruction in one step.
def relocations(G):
    for x,y in edges(G):
        if time.monotonic()-start>265:return
        ns=sorted(set(G[x])-{y})+sorted(set(G[y])-{x})
        if len(set(ns))!=4:continue
        base=G.copy();base.remove_edges_from(list(G.edges(x))+list(G.edges(y)))
        for j in (1,2,3):
            h,k=[i for i in range(1,4) if i!=j]
            add=[(ns[0],ns[j]),(ns[h],ns[k])]
            if any(base.has_edge(u,v) for u,v in add):continue
            R=base.copy();R.add_edges_from(add)
            E=edges(R);assert len(E)==63
            lib.prune(masks(R),x,y,flags)
            for i,(u,v) in enumerate(E):
                options=((1<<i)-1)&~flags[i]
                while options:
                    t=options&-options;options-=t
                    s,w=E[t.bit_length()-1]
                    if u in (s,w) or v in (s,w):continue
                    G2=R.copy();G2.remove_edges_from([(u,v),(s,w)])
                    G2.add_edges_from([(u,x),(x,v),(s,y),(y,w),(x,y)])
                    offer(G2,"relocate")
                    if len(graphs)>=31:return
i=0
while len(graphs)<31 and i<len(graphs) and time.monotonic()-start<265:
    relocations(graphs[i]);i+=1
    print("relocated parent",i-1,"members",len(graphs),"tested",tally["relocate"],
          "elapsed",round(time.monotonic()-start,1),flush=True)
print("distinct verified SAT",len(graphs),"tested",dict(tally))
```
