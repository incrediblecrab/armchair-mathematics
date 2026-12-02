```python
from pathlib import Path
import subprocess, time

work = Path.cwd() / "arm23_0u9_zttl"
assert (work / "g18").is_file(), "The order-18 census from turn 2 is missing."
(work / "remaining.cpp").write_text(r'''
#include "graphs.hpp"

// Edge IDs distinguish parallel edges. Enumerate perfect matchings by pairing
// the least unpaired vertex; the complement of each matching is a 2-factor.
struct Factors {
    const G& g;
    vector<E> es;
    int id[24][3]{}, ends[36]{}, incidentXor[24]{}, matched[24]{};
    H covered[36]{};
    bool even=false, collect;
    Factors(const G& graph,bool allPairs):g(graph),es(edges(g)),collect(allPairs){
        int deg[24]{};
        for(int e=0;e<(int)es.size();e++){
            auto [a,b]=es[e];ends[e]=a^b;
            id[a][deg[a]++]=e;id[b][deg[b]++]=e;
            incidentXor[a]^=e;incidentXor[b]^=e;
        }
        for(int v=0;v<g.n;v++)assert(deg[v]==3);
        visit((1u<<g.n)-1);
    }
    void cross(H a,H b){
        for(;a;a&=a-1)covered[__builtin_ctzll(a)]|=b;
    }
    bool factor(){
        U left=(1u<<g.n)-1;
        H cycles[12]{},odd[2]{};
        int nc=0,no=0;
        while(left){
            int s=__builtin_ctz(left),v=s;
            int e=id[v][id[v][0]==matched[v]];
            H c=0;int len=0;
            do {
                left^=1u<<v;c|=1ULL<<e;++len;
                v^=ends[e];e^=incidentXor[v]^matched[v];
            } while(v!=s);
            if(len&1){
                if(!collect || no==2)return false;
                odd[no++]=c;
            }
            cycles[nc++]=c;
        }
        if(!no){
            even=true;
            if(!collect)return true;
            for(int i=0;i<nc;i++)cross(cycles[i],cycles[i]);
        }else{
            assert(no==2);
            cross(odd[0],odd[1]);cross(odd[1],odd[0]);
        }
        return false;
    }
    bool visit(U free){
        if(!free)return factor();
        int v=__builtin_ctz(free);free^=1u<<v;
        for(int t=0;t<3;t++){
            int e=id[v][t],w=v^ends[e];
            if(!(free&(1u<<w)))continue;
            matched[v]=matched[w]=e;
            if(visit(free^(1u<<w)))return true;
        }
        return false;
    }
};

int digonCount(const G&g){
    int n=0;
    for(int v=0;v<g.n;v++){
        auto a=g.a[v];n+=(a[0]==a[1]||a[1]==a[2]||a[2]==a[0]);
    }
    return n/2; // Only used at orders >= 18, so there is no triple edge.
}

int main(){
    long long checked=0;
    for(int n=4;n<=12;n+=2)for(const auto &g:load("g"+to_string(n))){
        if(digons(g))continue;
        Factors f(g,true);
        pairs(g,f.es,[&](int i,int j){
            auto child=insertpair(g,f.es[i],f.es[j]);
            assert(bool(f.covered[i]&(1ULL<<j))==Factors(child,false).even);
            ++checked;
        });
    }
    cout<<"Direct child 2-factor comparisons: "<<checked<<endl;

    Census simple,oneBad;
    for(const auto &g:load("g18")){
        int d=digonCount(g);if(d>1)continue;
        auto es=edges(g);
        for(int v=0;v<g.n;v++){
            auto x=tri(g,v);if(!digons(x))simple.add(x);
        }
        if(!d)pairs(g,es,[&](int i,int j){simple.add(insertpair(g,es[i],es[j]));});

        // Opening a double-edge pole preserves 3-edge-colorability: its two
        // external edges must have the same color. Contracting the unique
        // digon in an order-20 one-digon graph leaves at most one digon.
        if(!Factors(g,false).even){
            for(auto e:es)if(!d || mult(g,e.first,e.second)==2){
                auto x=dip(g,e);assert(digonCount(x)==1);oneBad.add(x);
            }
        }
    }
    cout<<"Order 20 simple bridgeless: "<<simple.gs.size()
        <<"; noncolorable one-digon parents: "<<oneBad.gs.size()<<endl;
    assert(simple.gs.size()==497818);
    save("simple20",simple.gs);save("oneBad20",oneBad.gs);
    simple.table.clear();simple.table.rehash(0);

    Census bad;
    long long tris=0,pairN=0,pairBad=0,parentBad=0;
    auto triangles=[&](const G&g){
        for(int v=0;v<g.n;v++){
            auto x=tri(g,v);
            if(!digons(x)){++tris;bad.add(x);}
        }
    };
    for(const auto&g:oneBad.gs)triangles(g);
    for(const auto&g:simple.gs){
        Factors f(g,true);
        // A proper coloring of a triangle uses distinct external colors,
        // hence exists exactly when its contracted parent is colorable.
        if(!f.even){++parentBad;triangles(g);}
        pairs(g,f.es,[&](int i,int j){
            ++pairN;
            // In any child edge-coloring choose the matching containing the
            // new joining edge. Removing that edge gives a parent perfect
            // matching. Subdivision flips the parity of the two selected
            // cycles, or flips it twice on the same cycle. This is an iff.
            if(!(f.covered[i]&(1ULL<<j))){
                ++pairBad;bad.add(insertpair(g,f.es[i],f.es[j]));
            }
        });
    }
    assert(parentBad==1388);
    long long triGraphs=0,twoCuts=0;
    for(const auto&g:bad.gs){
        assert(g.n==22 && !digons(g) && !Factors(g,false).even);
        auto es=edges(g);assert(es.size()==33);
        bool hasTri=false,cut=false;
        for(auto [a,b]:es)for(int c:g.a[a])if(c!=b&&mult(g,b,c))hasTri=true;
        triGraphs+=hasTri;
        // A bridgeless graph has a two-edge cut iff deleting some edge leaves
        // a bridge. Non-tree edges' fundamental cycles give all cut tests:
        // two edges form a cut iff their cycle-basis incidence columns agree.
        int p[24],pe[24]{},depth[24]{},q[24],tail=1;bool tree[36]{};
        fill(p,p+g.n,-1);q[0]=0;p[0]=0;
        int idx[24][24];
        for(int i=0;i<33;i++){auto [a,b]=es[i];idx[a][b]=idx[b][a]=i;}
        for(int h=0;h<tail;h++){
            int a=q[h];for(int b:g.a[a])if(p[b]<0){
                p[b]=a;depth[b]=depth[a]+1;pe[b]=idx[a][b];
                tree[pe[b]]=true;q[tail++]=b;
            }
        }
        assert(tail==22);
        U col[33]{};int rank=0;
        for(int i=0;i<33;i++)if(!tree[i]){
            U bit=1u<<rank++;col[i]=bit;auto [a,b]=es[i];
            while(a!=b){
                if(depth[a]<depth[b])swap(a,b);
                col[pe[a]]|=bit;a=p[a];
            }
        }
        assert(rank==12);sort(col,col+33);assert(col[0]!=0);
        for(int i=1;i<33;i++)cut|=col[i-1]==col[i];
        twoCuts+=cut;
    }
    save("bad22",bad.gs);
    cout<<"Noncolorable simple order-20 parents: "<<parentBad
        <<"; simple triangle insertions from noncolorable parents: "<<tris<<endl;
    cout<<"Triangle-free child insertions: "<<pairN
        <<"; noncolorable before isomorphism reduction: "<<pairBad<<endl;
    cout<<"Distinct bridgeless non-3-edge-colorable simple order-22 kernels: "
        <<bad.gs.size()<<"; with triangles: "<<triGraphs
        <<"; with two-edge cuts: "<<twoCuts<<endl;
}
''')
t = time.monotonic()
subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", "remaining.cpp", "-o", "remaining"],
               cwd=work, check=True)
subprocess.run(["./remaining"], cwd=work, check=True, timeout=282)
print("Seconds:", round(time.monotonic() - t, 2), flush=True)
```
