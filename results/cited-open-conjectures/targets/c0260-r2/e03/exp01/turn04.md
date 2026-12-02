```python
import base64, json, shutil, subprocess, tempfile, time, zlib
from pathlib import Path
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
import networkx as nx
from pysat.solvers import Glucose4

t0 = time.monotonic()
pool = r"""c-qyL&2GXl49DMv^WMSEGL#AqSv6H`nx-IeVA2k3+WSk3<9wJ>+D-+!Ar(^Bv48nD*m+%i>{b1_0a(Kp{HFqSfCdbJ@^}76lP%pq?XRW3RuDhvFYA4RM>LV6k3q&mbRjSC5S$p>9EfJv@CXiU+$`=gq2XD_gzFPR)g~mX1_LmXP!ADuEJ?WCdDn(wp^a{}f5g#4c7#k&$K0zFIecjs7Z7q{$*Y3A_rcIuu?miDQrPlH@lcJ`usYFDM-5X<%x^bj+lz6|$AUM!UdS4f@<n^wPxwLz4n2#Zkyol{=u%D|u|idf(r7`baz@iln6+|YY{X)E2;a+FCIm-s3fb2i{p*e?qsY)Aw1N<Uccp?(4YAC37^gUpyRe&Z`xFSjh!A;savv_?NJG;m%-m8#giC6e_hGx*Xfj&(_tgeQR~wV7jgpST)#he|r}eNpM`)8V5F-CmzR%RdhcJ28dN^3I2M84tmYwzI2q$T1y9hCZPVOmI*5~W?lnGrArglBsBD4au)%AAJ+4ZtQvvs|$zD$eDgg7^0)!&z&$M)rQBD;8B4kw4Y=j7l<o*c}z2p@lSa<DU;9FER5CJ~x5gt4jKj_~aV&m?*P"""
parents = [nx.from_graph6_bytes(s.encode()) for s in json.loads(zlib.decompress(base64.b85decode(pool)))]
assert len(parents)==21

def edge(u,v): return (u,v) if u<v else (v,u)
def edges(g): return sorted(edge(u,v) for u,v in g.edges())
def serial(g):
    h = nx.Graph()
    h.add_nodes_from(range(len(g)))
    h.add_edges_from(edges(g))
    return nx.to_graph6_bytes(h,header=False).decode().strip()
def pack(obj):
    return base64.b85encode(zlib.compress(json.dumps(obj,separators=(",",":")).encode(),9)).decode()
def key(g):
    for u in g:
        dist = Counter(nx.single_source_shortest_path_length(g,u).values())
        g.nodes[u]["k"] = tuple(dist[i] for i in range(len(dist)))
    return tuple(sorted(g.nodes[u]["k"] for u in g))
def same(a,b): return a["k"]==b["k"]
def columns(g):
    col = dict.fromkeys(edges(g),0)
    for k,cy in enumerate(nx.cycle_basis(g)):
        for a,b in zip(cy,cy[1:]+cy[:1]):
            col[edge(a,b)] |= 1<<k
    return col
def cyclic4plus(g):
    if not nx.is_connected(g): return False
    col = columns(g)
    by = {v:e for e,v in col.items()}
    if 0 in by or len(col)!=len(by): return False
    for a,b in combinations(col,2):
        c = by.get(col[a]^col[b])
        if c is not None and not (set(a)&set(b)&set(c)): return False
    return True

# Recover missing parent representatives without rerunning the order-44 coloring census.
# Move an H consisting of two adjacent vertices and their four arms, or re-pair three edges.
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
using T=uint64_t;
using E=pair<int,int>;
struct G {
    array<T,44> a{};
    void flip(int u,int v) {a[u]^=T(1)<<v; a[v]^=T(1)<<u;}
};
int idx(T b){return __builtin_ctzll(b);}
T bit(int i){return T(1)<<i;}
const T full=bit(44)-1;
vector<E> edges(const G& g){
    vector<E> r;
    for(int u=0;u<44;++u) for(T n=g.a[u]&~(bit(u+1)-1);n;n&=n-1)
        r.emplace_back(u,idx(n));
    return r;
}
bool girth5(const G& g){
    for(int u=0;u<44;++u){
        T seen=g.a[u];
        for(T n=g.a[u];n;n&=n-1){
            T x=g.a[idx(n)]&~bit(u);
            if(x&seen)return false;
            seen|=x;
        }
    }
    return true;
}
bool search(const G& g,T rem,array<T,44>& mate,bool& four){
    if(!rem){
        T unseen=full;
        int odd=0;
        while(unseen){
            int s=idx(unseen),u=s,sz=0;
            T prev=0;
            do {
                ++sz; unseen^=bit(u);
                T next=g.a[u]&~(mate[u]|prev);
                prev=bit(u); u=idx(next);
            } while(u!=s);
            odd+=sz&1;
        }
        four|=(odd==4);
        return odd<4;
    }
    int u=idx(rem);
    T tail=rem^bit(u);
    for(T opts=g.a[u]&tail;opts;opts&=opts-1){
        int v=idx(opts);
        mate[u]=bit(v); mate[v]=bit(u);
        if(search(g,tail^bit(v),mate,four))return true;
    }
    return false;
}
void test(const G& g){
    if(!girth5(g))return;
    array<T,44> mate{};
    bool four=false;
    if(search(g,full,mate,four)||!four)return;
    for(T x:g.a)cout<<x<<' ';
    cout<<'\n';
}
int main(){
    G g; int mode;
    cin>>mode;
    for(T& a:g.a)cin>>a;
    auto es=edges(g);
    if(mode==3){
        for(size_t i=0;i<es.size();i++)for(size_t j=0;j<i;j++)for(size_t k=0;k<j;k++){
            E old[]={es[i],es[j],es[k]};
            T ends=0;
            for(E e:old)ends|=bit(e.first)|bit(e.second);
            if(__builtin_popcountll(ends)!=6)continue;
            for(int mask=0;mask<8;mask++){
                E e[3]={old[0],old[1],old[2]};
                for(int l=0;l<3;l++)if(mask&(1<<l))swap(e[l].first,e[l].second);
                bool ok=true;
                for(int l=0;l<3;l++)if(g.a[e[l].first]&bit(e[(l+1)%3].second))ok=false;
                if(!ok)continue;
                G h=g;
                for(auto[u,v]:old)h.flip(u,v);
                for(int l=0;l<3;l++)h.flip(e[l].first,e[(l+1)%3].second);
                test(h);
            }
        }
        return 0;
    }
    for(auto[u,v]:es){
        G h=g;
        h.flip(u,v);
        auto suppress=[&](int w){
            int a=idx(h.a[w]); h.flip(w,a);
            int b=idx(h.a[w]); h.flip(w,b);
            h.flip(a,b);
            return E(a,b);
        };
        E ab=suppress(u),cd=suppress(v);
        auto choices=edges(h);
        for(size_t i=0;i<choices.size();++i)for(size_t j=0;j<i;++j){
            E e=choices[i],f=choices[j];
            int old=int(e==ab||e==cd)+int(f==ab||f==cd);
            if(old!=(mode==1?1:0))continue;
            auto [a,b]=e; auto [c,d]=f;
            T end=bit(c)|bit(d);
            if((bit(a)|bit(b)|h.a[a]|h.a[b])&end)continue;
            G k=h; k.flip(a,b); k.flip(c,d); k.flip(u,v);
            k.flip(u,a); k.flip(u,b); k.flip(v,c); k.flip(v,d);
            test(k);
        }
    }
}
'''
pb = defaultdict(list)
for g in parents: pb[key(g)].append(g)
cc = shutil.which("c++") or shutil.which("g++")
if cc:
    with tempfile.TemporaryDirectory() as td:
        src,exe = Path(td)/"moves.cc",Path(td)/"moves"
        src.write_text(cpp)
        subprocess.run([cc,"-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
        for mode in (1,2,3):
            scanned = 0
            for g in parents:
                if len(parents)==31 or time.monotonic()-t0>=235: break
                masks = [sum(1<<v for v in g[u]) for u in range(len(g))]
                text = subprocess.check_output([str(exe)],input=" ".join(map(str,[mode]+masks)),text=True)
                for line in set(text.splitlines()):
                    h = nx.Graph()
                    h.add_nodes_from(range(44))
                    for u,nb in enumerate(map(int,line.split())):
                        while nb:
                            b = nb&-nb
                            nb ^= b
                            v = b.bit_length()-1
                            if u<v: h.add_edge(u,v)
                    if not cyclic4plus(h): continue
                    fp = key(h)
                    if any(nx.is_isomorphic(h,q,node_match=same) for q in pb[fp]): continue
                    pb[fp].append(h)
                    parents.append(h)
                    if len(parents)==31: break
                scanned += 1
            print("Move mode / parents searched / pool size:",mode,scanned,len(parents),flush=True)
            if len(parents)==31 or time.monotonic()-t0>=235: break
print("New parent representatives beyond preceding 21:",[serial(g) for g in parents[21:]],flush=True)

def cutparts(g):
    col = columns(g)
    bins = defaultdict(list)
    for a,b in combinations(col,2): bins[col[a]^col[b]].append((a,b))
    for group in bins.values():
        for (a,b),(c,d) in combinations(group,2):
            if b>=c: continue
            cut = (a,b,c,d)
            h = g.copy()
            h.remove_edges_from(cut)
            parts = list(nx.connected_components(h))
            if len(parts)!=2 or any(h.subgraph(p).number_of_edges()<len(p) for p in parts): continue
            if any((u in parts[0])==(v in parts[0]) for u,v in cut): continue
            assert len({v for e in cut for v in e})==8
            yield parts

hs,hb,orig = [],defaultdict(list),[]
ncuts = 0
for pi,g in enumerate(parents):
    for parts in cutparts(g):
        ncuts += 1
        for p in parts:
            vs = sorted(p)
            h = nx.relabel_nodes(g.subgraph(vs),dict(zip(vs,range(len(vs)))),copy=True)
            fp = key(h)
            if any(nx.is_isomorphic(h,hs[k],node_match=same) for k in hb[fp]): continue
            hb[fp].append(len(hs))
            hs.append(h)
            orig.append((pi,vs))
print("Parents / matching cyclic cuts / nonisomorphic fragment types:",len(parents),ncuts,len(hs),flush=True)

def verify(g,col):
    assert set(col)==set(edges(g)) and all(c in range(6) for c in col.values())
    for c in range(6):
        es = {e for e in col if col[e]==c}
        vs = {v for e in es for v in e}
        assert len(vs)==2*len(es)
        if c>=2: assert set(edges(g.subgraph(vs)))==es
def screen(h):
    n = len(h)
    p = sorted(v for v,d in h.degree if d==2)
    assert len(set(p))==4 and all(d in (2,3) for _,d in h.degree)
    g = h.copy()
    g.add_edges_from((u,n+i) for i,u in enumerate(p))
    es = edges(g)
    L = nx.line_graph(g)
    ids = {e:i for i,e in enumerate(es)}
    cnf = []
    def x(i,c): return 6*i+c+1
    for i,(u,v) in enumerate(es):
        cnf.append([x(i,c) for c in range(6)])
        cnf.extend([-x(i,c),-x(i,d)] for c,d in combinations(range(6),2))
        if v>=n: cnf.append([x(i,0)])
        elif u in p or v in p: cnf.extend([[-x(i,4)],[-x(i,5)]])
    for e in L:
        i = ids[edge(*e)]
        for f,d in nx.single_source_shortest_path_length(L,e,cutoff=2).items():
            j = ids[edge(*f)]
            if i<j: cnf.extend([-x(i,c),-x(j,c)] for c in range(0 if d==1 else 2,6))
    with Glucose4(bootstrap_with=cnf) as s:
        if not s.solve(): return None
        pos = set(i for i in s.get_model() if i>0)
    col = {e:next(c for c in range(6) if x(i,c) in pos) for i,e in enumerate(es)}
    verify(g,col)
    assert all(col[v,n+i]==0 for i,v in enumerate(p))
    assert all(col[e]<4 for e in edges(h) if set(e)&set(p))
    return "".join(str(col[e]) for e in es)

ws = [screen(h) for h in hs]
pairs = [(i,j) for i,j in combinations_with_replacement(range(len(hs)),2) if len(hs[i])+len(hs[j])>44]
rem = [(i,j) for i,j in pairs if ws[i] is None or ws[j] is None]
print("Fragments by (order, passes):",sorted(Counter((len(h),w is not None) for h,w in zip(hs,ws)).items()))
print("Excluded pairs by order:",sorted(Counter(len(hs[i])+len(hs[j]) for i,j in pairs).items()))
print("Pairs / pairs certified for every bijection / unresolved pairs:",
      len(pairs),len(pairs)-len(rem),len(rem))
print("Certified labeled bijections:",24*(len(pairs)-len(rem)),"elapsed",round(time.monotonic()-t0,1))
if rem:
    print("Unresolved fragment indices and graph6:",[(i,serial(hs[i])) for i,w in enumerate(ws) if w is None])
```
