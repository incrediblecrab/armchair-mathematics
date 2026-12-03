```python
import subprocess, tempfile
from pathlib import Path
import networkx as nx
from collections import Counter

# Regenerate the low-degree catalog independently of the old outer cap.
# Communicate survivors through stdout; do not rely on files across runs.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using U=unsigned;
using V=uint64_t;
struct G { U a[17]={}; };
int pc(U x){return __builtin_popcount(x);}
int idx(U x){return __builtin_ctz(x);}
U bit(int i){return 1u<<i;}
#define EACH(i,m) for(U _s##i=(m); _s##i; _s##i&=_s##i-1) \
                       for(int i=idx(_s##i), _once##i=1; _once##i; _once##i=0)

U component(const G& g,U s){
    U reached=s&-s,front=reached;
    while(front){
        U n=0; EACH(i,front) n|=g.a[i];
        front=n&s&~reached; reached|=front;
    }
    return reached;
}

// Test only paths containing the added vertex w. Up to reversal,
// its position is first, second or third.
bool tail(const G& g,int v,U free,int need){
    U a=g.a[v]&free;
    if(need==1) return a;
    EACH(i,a) if(tail(g,i,free&~g.a[v],need-1)) return true;
    return false;
}
bool newpath(const G& g,int w){
    U f=bit(w)-1;
    if(tail(g,w,f,5)) return true;
    EACH(t,g.a[w]){
        U ft=f&~(g.a[t]|bit(t));
        if(tail(g,w,ft,4)) return true;
        EACH(u,g.a[t]&f&~g.a[w])
            if(tail(g,w,ft&~g.a[u]&~bit(u),3)) return true;
    }
    return false;
}
G extend(G g,int n,U s){
    EACH(i,s) g.a[i]|=bit(n);
    g.a[n]=s;
    return g;
}

using Key=pair<V,V>;
struct Hash {
    size_t operator()(const Key& k) const {
        V z=k.first*0x9e3779b97f4a7c15ULL+k.second;
        z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
        z=(z^(z>>27))*0x94d049bb133111ebULL;
        return z^(z>>31);
    }
};
// Ordered equitable refinement, followed by individualization. Only
// literal twin swaps are skipped. The stored key contains all edge bits.
Key canon(const G& g,int n,array<U,16> cells,int nc){
    for(int pivot=0;pivot<nc;++pivot){
        U p=cells[pivot];
        array<U,16> next{};
        int nn=0;
        for(int j=0;j<nc;++j){
            U s=cells[j];
            if(!(s&(s-1))){next[nn++]=s;continue;}
            U bucket[16]={};
            EACH(i,s) bucket[pc(g.a[i]&p)]|=bit(i);
            for(int k=0;k<=pc(p);++k) if(bucket[k]) next[nn++]=bucket[k];
        }
        if(nn!=nc){cells=next;nc=nn;pivot=-1;}
    }
    if(nc==n){
        Key res{0,0};
        for(int j=1;j<n;++j){
            U r=g.a[idx(cells[j])];
            for(int i=0;i<j;++i){
                res.first=(res.first<<1)|(res.second>>63);
                res.second=(res.second<<1)|bool(r&cells[i]);
            }
        }
        return res;
    }
    int z=-1;
    for(int i=0;i<nc;++i)
        if(pc(cells[i])>1 && (z<0 || pc(cells[i])<pc(cells[z]))) z=i;
    Key best{~V(0),~V(0)};
    U prev=0;
    EACH(x,cells[z]){
        bool equiv=false;
        EACH(y,prev) if(!((g.a[x]^g.a[y])&~(bit(x)|bit(y)))) {equiv=true;break;}
        if(equiv) continue;
        prev|=bit(x);
        auto c=cells;
        for(int i=nc;i>z;--i)c[i]=c[i-1];
        c[z]=bit(x);c[z+1]&=~bit(x);
        best=min(best,canon(g,n,c,nc+1));
    }
    return best;
}
bool easy(const G& g,U c){
    while(c&(c-1)){
        bool removed=false;
        EACH(x,c){
            EACH(y,g.a[x]&c)
                if(!((g.a[x]|bit(x))&c&~(g.a[y]|bit(y)))){
                    c^=bit(x);removed=true;break;
                }
            if(removed) break;
        }
        if(!removed) return false;
    }
    return true;
}
bool guardwins(const G& g,int n){
    U f=bit(n)-1;
    for(int h=0;h<n;++h){
        U rem=f&~(g.a[h]|bit(h));
        bool all=true;
        while(rem){
            U c=component(g,rem);
            if(!easy(g,c)){all=false;break;}
            rem^=c;
        }
        if(all)return true;
    }
    return false;
}
// Exact bounded-turn attraction, factored over the two independent cop
// coordinates. W is measured just before a cop move.
bool two(const G& g,int n,int nr){
    U full=bit(nr)-1,C[17],W[17][17]={},B[17][17],M[17][17];
    for(int i=0;i<n;++i) C[i]=g.a[i]|bit(i);
    for(int i=0;i<n;++i) for(int j=0;j<n;++j){
        W[i][j]=(C[i]|C[j])&full;
        if(W[i][j]==full) return true;
    }
    while(true){
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            U bad=full^W[i][j],spread=bad;
            EACH(r,bad) spread|=C[r];
            B[i][j]=full&~spread;
        }
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            U b=0;EACH(x,C[i]) b|=B[x][j];
            M[i][j]=b;
        }
        bool change=false;
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            U a=W[i][j];EACH(y,C[j])a|=M[i][y];
            if(a==full) return true;
            change|=(a!=W[i][j]);W[i][j]=a;
        }
        if(!change)return false;
    }
}
long long res=0,pathOK=0,live=0,hasOK=0,hasLive=0;
void screen(const G& g){
    if(guardwins(g,14)||two(g,14,14))return;
    ++res;
    vector<U> survivors;
    int ok=0;
    for(U t=1;t<bit(14);++t){
        if(pc(t)>7)continue;
        G x=extend(g,14,t);
        if(newpath(x,14))continue;
        G y=extend(x,15,bit(14));
        if(newpath(y,15))continue;
        ++ok;
        if(!two(y,16,14))survivors.push_back(t);
    }
    pathOK+=ok;live+=survivors.size();hasOK+=bool(ok);hasLive+=!survivors.empty();
    if(!survivors.empty()){
        printf("H");for(int i=0;i<14;++i)printf(" %u",g.a[i]);
        printf(" viable T:");for(U s:survivors)printf(" %u",s);
        puts("");fflush(stdout);
    }
}
int main(){
    vector<G> layer(1);
    auto start=chrono::steady_clock::now();
    for(int n=1;n<14;++n){
        vector<G> next;
        unordered_set<Key,Hash> seen;
        size_t accepted=0;
        for(const G& g:layer){
            U all=bit(n)-1,allow=0,noncut=0;
            int ds[16],mind=15;
            for(int i=0;i<n;++i){
                ds[i]=pc(g.a[i]);
                if(ds[i]<5)allow|=bit(i);
                U rest=all^bit(i);
                if(component(g,rest)==rest){
                    noncut|=bit(i);mind=min(mind,ds[i]);
                }
            }
            // Delete a minimum-degree noncut vertex in the child.
            // If its degree is >=2, each parent noncut remains noncut.
            for(int d=1;d<=min({n,5,mind+1});++d){
                U req=0;
                EACH(i,noncut)if(ds[i]<d)req|=bit(i);
                if(req&~allow || pc(req)>d)continue;
                U avail=allow&~req;
                auto gen=[&](auto&& self,U a,int k,U s)->void{
                    if(k){
                        while(pc(a)>=k){
                            U v=a&-a;a^=v;self(self,a,k-1,s|v);
                        }
                        return;
                    }
                    G x=extend(g,n,s);
                    if(newpath(x,n))return;
                    array<U,16> cells{};cells[0]=bit(n+1)-1;
                    if(!seen.insert(canon(x,n+1,cells,1)).second)return;
                    ++accepted;
                    if(n+1==14)screen(x);else next.push_back(x);
                };
                gen(gen,avail,d-pc(req),req);
            }
        }
        layer.swap(next);
        printf("n=%d catalog=%zu time=%.2f\n",n+1,accepted,
               chrono::duration<double>(chrono::steady_clock::now()-start).count());
        fflush(stdout);
    }
    printf("two-resistant=%lld H-with-path-ok=%lld footprints-path-ok=%lld H-with-live=%lld live-footprints=%lld\n",res,hasOK,pathOK,hasLive,live);
}
'''
atlas = Counter(len(g) for g in nx.graph_atlas_g() if len(g) and nx.is_connected(g)
                and max(dict(g.degree()).values()) <= 5
                and not any(nx.is_isomorphic(g.subgraph(s), nx.path_graph(6))
                            for s in __import__('itertools').combinations(g, 6)))
print("independent atlas counts", sorted(atlas.items()), flush=True)
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p/"catalog.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"catalog.cpp"),"-o",str(p/"catalog")],check=True)
    subprocess.run([str(p/"catalog")],check=True)
```
