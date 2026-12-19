```python
from pathlib import Path
import subprocess
w, = Path(".").glob("petersen-mix-*/mix.py")
w = w.parent
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using M=unsigned;
int pop(M m){return __builtin_popcount(m);}
int first(M m){return __builtin_ctz(m);}
struct G{
    int n=0;
    array<M,20> a{};
    void edge(int x,int y){assert(x!=y && !(a[x]>>y&1));a[x]|=1u<<y;a[y]|=1u<<x;}
    void del(int x,int y){assert(a[x]>>y&1);a[x]^=1u<<y;a[y]^=1u<<x;}
    vector<pair<int,int>> edges()const{
        vector<pair<int,int>> e;
        for(int i=0;i<n;++i)for(int j=0;j<i;++j)if(a[i]>>j&1)e.emplace_back(i,j);
        return e;
    }
    int root()const{for(int i=0;i<n;++i)if(pop(a[i])==2)return i;abort();}
};
using Cells=vector<M>;
string canonical(const G&g, Cells c){
    // Equitable refinement followed by exhaustive individualization. No hash-only identifications.
    bool changed=true;
    while(changed){
        changed=false;
        for(size_t j=0;j<c.size();++j){
            M splitter=c[j];
            Cells d;
            for(M cell:c){
                if(!(cell&(cell-1))){d.push_back(cell);continue;}
                M bins[4]={};
                for(M k=cell;k;k&=k-1){
                    int v=first(k);bins[pop(g.a[v]&splitter)]|=1u<<v;
                }
                for(M b:bins)if(b)d.push_back(b);
            }
            if(d.size()!=c.size()){c.swap(d);changed=true;break;}
        }
    }
    int idx=-1,small=100;
    for(int i=0;i<(int)c.size();++i){
        int k=pop(c[i]);if(k>1 && k<small){idx=i;small=k;}
    }
    if(idx==-1){
        string s;
        for(int i=0;i<g.n;++i){
            M r=0;
            for(int j=0;j<i;++j)if(g.a[first(c[i])]&c[j])r|=1u<<j;
            s+=char(r&255);s+=char(r>>8);
        }
        return s;
    }
    M cell=c[idx], seen=0;
    string best;
    for(M k=cell;k;k&=k-1){
        int v=first(k);M b=1u<<v;
        bool twin=false;
        for(M t=seen;t;t&=t-1){
            int u=first(t);
            if(!((g.a[u]^g.a[v])&~(b|(1u<<u)))){twin=true;break;}
        }
        if(twin)continue;
        seen|=b; Cells d=c;d[idx]=b;d.insert(d.begin()+idx+1,cell^b);
        string s=canonical(g,d);if(best.empty()||s<best)best=move(s);
    }
    return best;
}
vector<G> cub[17],pole[17];
void add(G g,unordered_set<string>&keys,vector<G>&out,bool isp){
    M all=(1u<<g.n)-1,r=isp?(1u<<g.root()):0;
    for(int i=0;i<g.n;++i)assert(pop(g.a[i])==3-int(bool(r&(1u<<i))));
    Cells c;if(r)c.push_back(r);c.push_back(all^r);
    if(keys.insert(canonical(g,c)).second)out.push_back(g);
}
void diamond(G&g,int a,int b,int c,int d){g.edge(a,b);g.edge(a,c);g.edge(b,c);g.edge(b,d);g.edge(c,d);}
int main(){
    const int expected[]={0,0,1,2,5,19,85,509,4060};
    for(int n=4;n<=16;++n){
        unordered_set<string> keys;
        if(n%2){
            if(n>11)continue; // a bridge side has at least five vertices
            auto put=[&](G g){add(g,keys,pole[n],true);};
            for(auto&h:cub[n-1])for(auto [x,y]:h.edges()){
                G g=h;int r=g.n++;g.del(x,y);g.edge(x,r);g.edge(r,y);put(g);
            }
            for(auto h:pole[n-2]){
                int t=h.root(),a=h.n++,b=h.n++;int x=first(h.a[t]),y=first(h.a[t]^(1u<<x));
                h.del(t,x);h.del(t,y);h.edge(t,a);h.edge(t,b);h.edge(a,b);h.edge(a,x);h.edge(b,y);put(h);
            }
            for(auto h:pole[n-4]){
                int t=h.root(),a=h.n;h.n+=4;diamond(h,a,a+1,a+2,a+3);h.edge(t,a);put(h);
            }
            cout<<"rooted one-poles "<<n<<" "<<pole[n].size()<<endl;
            continue;
        }
        auto put=[&](G g){add(g,keys,cub[n],false);};
        if(n==4){G g;g.n=4;for(int i=0;i<4;i++)for(int j=0;j<i;j++)g.edge(i,j);put(g);}
        for(auto&h:cub[n-2]){
            auto es=h.edges();
            for(size_t i=0;i<es.size();++i)for(size_t j=0;j<i;++j){
                auto [a,b]=es[i];auto [c,d]=es[j];G g=h;int x=g.n++,y=g.n++;
                g.del(a,b);g.del(c,d);g.edge(a,x);g.edge(b,x);g.edge(c,y);g.edge(d,y);g.edge(x,y);put(g);
            }
        }
        for(int k=5;k<=n/2;k+=2)for(auto&h:pole[k])for(auto&j:pole[n-k]){
            G g=h;g.n=n;for(auto [a,b]:j.edges())g.edge(k+a,k+b);g.edge(h.root(),k+j.root());put(g);
        }
        // Remaining irreducible bridgeless cores: a diamond ring, or at order 14
        // two bare vertices with each of three parallel connections expanded by a diamond.
        if(n>=8 && n%4==0){
            G g;g.n=n;
            for(int i=0;i<n;i+=4){diamond(g,i,i+1,i+2,i+3);g.edge(i+3,(i+4)%n);}put(g);
        }
        if(n==14){
            G g;g.n=14;for(int i=2;i<14;i+=4){diamond(g,i,i+1,i+2,i+3);g.edge(0,i);g.edge(1,i+3);}put(g);
        }
        cout<<"connected cubic "<<n<<" "<<cub[n].size()<<" expected "<<expected[n/2]<<endl;
        assert(cub[n].size()==size_t(expected[n/2]));
        ofstream f("cubic"+to_string(n)+".rows");
        for(auto&g:cub[n]){
            for(int i=0;i<n;++i)f<<g.a[i]<<(i+1==n?'\n':' ');
        }
    }
}
'''
(w/"census.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17","census.cpp","-o","census"],cwd=w,check=True)
subprocess.run(["./census"],cwd=w,check=True,timeout=265)
```
