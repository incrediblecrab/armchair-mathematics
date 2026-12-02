```python
import base64, ctypes.util, importlib.util, itertools as it, pathlib, shutil, subprocess, tempfile, time, zlib
import networkx as nx

old = pathlib.Path("packing4-qpdrn3px")
work = old if (old/"small.bin").is_file() else pathlib.Path(tempfile.mkdtemp(prefix="snark4-", dir="."))
print("Work:", work.resolve(), "previous archive available:", (work/"small.bin").is_file(), flush=True)
print("Local graph software:", {x: bool(importlib.util.find_spec(x)) for x in
       ("igraph","pynauty","sage","graph_tool")}, {x: ctypes.util.find_library(x)
       for x in ("nauty","bliss","igraph")}, flush=True)

# Generate candidate snark bases, not candidate packing obstructions. Keep only
# girth >=5, cyclically 4-edge-connected, non-3-edge-colourable cubic graphs.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
using E=pair<int,int>;
int ix(U b){return __builtin_ctz(b);}
int pc(U b){return __builtin_popcount(b);}
U B(int i){return U(1)<<i;}
struct G {
    int n=0;
    array<U,28> a{};
    void add(int i,int j){a[i]|=B(j);a[j]|=B(i);}
    void del(int i,int j){a[i]&=~B(j);a[j]&=~B(i);}
    vector<E> edges()const{
        vector<E> e;
        for(int i=0;i<n;i++)for(U s=a[i]&~(B(i+1)-1);s;s&=s-1)e.emplace_back(i,ix(s));
        return e;
    }
    bool girth5()const{
        for(int i=0;i<n;i++){
            U z=a[i], seen=z;
            for(;z;z&=z-1){
                U t=a[ix(z)]&~B(i);
                if(t&seen)return false;
                seen|=t;
            }
        }
        return true;
    }
    bool evenComplement(const array<U,28>& mate)const{
        U seen=0;
        for(int v=0;v<n;v++)if(!(B(v)&seen)){
            int u=v,k=0;U prev=0;
            do{
                seen|=B(u);++k;
                U next=(a[u]&~mate[u])&~prev;
                prev=B(u);u=ix(next);
            }while(u!=v);
            if(k&1)return false;
        }
        return true;
    }
    bool colour(U rem,array<U,28>& mate)const{
        if(!rem)return evenComplement(mate);
        int v=-1,best=4; U opts=0;
        for(U t=rem;t;t&=t-1){
            int i=ix(t);U o=rem&a[i];int k=pc(o);
            if(k<best){v=i;opts=o;best=k;if(k<=1)break;}
        }
        for(;opts;opts&=opts-1){
            int u=ix(opts);mate[v]=B(u);mate[u]=B(v);
            if(colour(rem^B(v)^B(u),mate))return true;
        }
        return false;
    }
    bool colourable()const{
        array<U,28> m{};int u=ix(a[0]);
        m[0]=B(u);m[u]=1;
        return colour((B(n)-1)^1^B(u),m);
    }
    bool properCuts()const{
        // A set of edges is a cut iff its mod-two incidence with every
        // fundamental cycle vanishes. Only vertex stars may be 3-edge cuts.
        int par[28]{},ord[28]{},tail=1;U seen=1;
        for(int j=0;j<tail;j++){
            int v=ord[j];
            for(U t=a[v]&~seen;t;t&=t-1){
                int w=ix(t);seen|=B(w);par[w]=v;ord[tail++]=w;
            }
        }
        if(tail!=n)return false;
        par[0]=-1;
        auto es=edges();vector<U> sig(es.size());int h=0;
        U accum[28]{};int tree[28]{};
        for(int j=0;j<(int)es.size();j++){
            auto [u,v]=es[j];
            if(par[u]==v)tree[u]=j;
            else if(par[v]==u)tree[v]=j;
            else{sig[j]=B(h++);accum[u]^=sig[j];accum[v]^=sig[j];}
        }
        for(int j=n-1;j>=1;j--){int v=ord[j];sig[tree[v]]=accum[v];accum[par[v]]^=accum[v];}
        for(int i=0;i<(int)es.size();i++){
            if(!sig[i])return false;
            for(int j=0;j<i;j++){
                if(sig[i]==sig[j])return false;
                for(int k=0;k<j;k++)if((sig[i]^sig[j])==sig[k]){
                    auto [x,y]=es[i];
                    auto has=[&](int t,int v){return es[t].first==v||es[t].second==v;};
                    if(!((has(j,x)&&has(k,x))||(has(j,y)&&has(k,y))))return false;
                }
            }
        }
        return true;
    }
    string g6(const vector<int>& order)const{
        string s(1,char(63+n));int val=0,k=0;
        for(int j=1;j<n;j++)for(int i=0;i<j;i++){
            val=2*val+!!(a[order[i]]&B(order[j]));
            if(++k==6){s+=char(63+val);val=k=0;}
        }
        if(k)s+=char(63+(val<<(6-k)));
        return s;
    }
    string canon(vector<U> cells)const{
        for(;;){
            bool change=false;
            for(int j=0;j<(int)cells.size()&&!change;j++){
                U c=cells[j];if(!(c&(c-1)))continue;
                for(U h:cells){
                    U part[4]{};
                    for(U t=c;t;t&=t-1)part[pc(a[ix(t)]&h)]|=t&-t;
                    vector<U> spl;for(U u:part)if(u)spl.push_back(u);
                    if(spl.size()>1){
                        cells.erase(cells.begin()+j);cells.insert(cells.begin()+j,spl.begin(),spl.end());
                        change=true;break;
                    }
                }
            }
            if(!change)break;
        }
        int j=-1,best=n+1;
        for(int i=0;i<(int)cells.size();i++){int k=pc(cells[i]);if(k>1&&k<best){j=i;best=k;}}
        if(j<0){
            vector<int> p;for(U c:cells)p.push_back(ix(c));return g6(p);
        }
        U c=cells[j];cells.insert(cells.begin()+j,0);
        string ans;
        for(U t=c;t;t&=t-1){
            U b=t&-t;cells[j]=b;cells[j+1]=c^b;
            string x=canon(cells);if(ans.empty()||x<ans)ans=x;
        }
        return ans;
    }
};
map<string,G> db;vector<G> queueG;
uint64_t total=0,passed=0;
void offer(const G& g){
    ++total;
    if(!g.girth5()||g.colourable()||!g.properCuts())return;
    ++passed;
    string s=g.canon({B(g.n)-1});
    if(db.emplace(s,g).second)queueG.push_back(g);
}
void mutate(const G& g){
    int n=g.n;
    auto es=g.edges();
    for(int i=0;i<(int)es.size();i++)for(int j=0;j<i;j++){
        auto [a,b]=es[i];auto [c,d]=es[j];
        if(a==c||a==d||b==c||b==d)continue;
        G t=g;t.del(a,b);t.del(c,d);
        for(int k=0;k<2;k++){
            if(!((t.a[a]&B(c))||(t.a[b]&B(d)))){
                G q=t;q.add(a,c);q.add(b,d);offer(q);
            }
            swap(c,d);
        }
        if(n<26){
            t.n+=2;t.add(a,n);t.add(b,n);t.add(c,n+1);t.add(d,n+1);t.add(n,n+1);offer(t);
        }
    }
    // Replace a three-vertex path by a pentagon, with every bijection of
    // the five dangling edges modulo the dihedral symmetries of the pentagon.
    if(n<26)for(int b=0;b<n;b++)for(U u=g.a[b];u;u&=u-1)for(U v=u&(u-1);v;v&=v-1){
        int a=ix(u),c=ix(v);
        U outside=(g.a[a]|g.a[b]|g.a[c])&~(B(a)|B(b)|B(c));
        if(pc(outside)!=5)continue;
        vector<int> p;for(U t=outside;t;t&=t-1)p.push_back(ix(t));
        G t=g;t.n+=2;
        for(int x:{a,b,c})for(U s=t.a[x];s;s&=s-1)t.del(x,ix(s));
        int cyc[5]={a,b,c,n,n+1};
        for(int j=0;j<5;j++)t.add(cyc[j],cyc[(j+1)%5]);
        do{if(p[1]<p[4]){
            G q=t;for(int j=0;j<5;j++)q.add(cyc[j],p[j]);offer(q);
        }}while(next_permutation(p.begin()+1,p.end()));
    }
}
G read6(string s){
    G g;g.n=s[0]-63;int k=0;
    for(int j=1;j<g.n;j++)for(int i=0;i<j;i++,k++)if(((s[1+k/6]-63)>>(5-k%6))&1)g.add(i,j);
    return g;
}
int main(){
    string s;
    while(getline(cin,s))if(!s.empty())offer(read6(s));
    for(size_t j=0;j<queueG.size();j++){G g=queueG[j];mutate(g);}
    for(auto& kv:db)cout<<kv.first<<'\n';
    cerr<<"candidates "<<total<<", passing snark tests before canonical dedup "<<passed<<endl;
}
'''
(work/"snark.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17","snark.cpp","-o","snark"],cwd=work,check=True)
P=nx.petersen_graph()
F=nx.Graph()
for i in range(5):
    for j in (1,2,3):
        F.add_edge(4*i,4*i+j)
        F.add_edge(4*i+j,4*((i+1)%5)+(j if i<4 or j==1 else 5-j))
assert len(F)==20 and all(d==3 for _,d in F.degree())
seeds=[P,F]
for cut in [((0,1),(2,3)),((0,1),(7,9)),((0,1),(2,7))]:
    assert all(P.has_edge(*e) for e in cut)
    A=P.copy(); A.remove_edges_from(cut)
    B=P.copy(); B.remove_nodes_from((0,1))
    for perm in it.permutations([2,4,5,6]):
        H=nx.compose(A,nx.relabel_nodes(B,lambda i:i+10))
        H.add_edges_from((u,v+10) for u,v in zip(sum(cut,()),perm))
        seeds.append(H)
seed=b"\n".join(nx.to_graph6_bytes(g,header=False).strip() for g in seeds)+b"\n"
t=time.monotonic()
run=subprocess.run(["./snark"],cwd=work,input=seed,stdout=subprocess.PIPE,timeout=240,check=True)
cat=run.stdout
(work/"snarks.g6").write_bytes(cat)
from collections import Counter
cnt=Counter(s[0]-63 for s in cat.splitlines())
print("Distinct snark bases reached:",sorted(cnt.items()),"seconds",round(time.monotonic()-t,2),flush=True)
blob=base64.b64encode(zlib.compress(cat,9)).decode()
print("Catalogue size (base64 chars):",len(blob),flush=True)
if not (work/"small.bin").exists() or len(blob)<3000:
    print("Catalogue:",blob,flush=True)
```
