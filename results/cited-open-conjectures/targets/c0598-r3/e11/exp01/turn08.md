```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

# Complete the two resistant Q's from the six-extra census in (9,9,8).
# In both, all six extras are already in Q. The remaining four vertices
# of R are marked, so their edges to all other marks are fixed by the
# representative core. Enumerate their six-bit extra-neighborhoods.
source = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using M=uint32_t;
int pc(M x){return __builtin_popcount(x);}
int ix(M x){return __builtin_ctz(x);}
M bit(int i){return M(1)<<i;}
struct G {
    int n=0; array<M,24> a{};
    M full()const{return bit(n)-1;}
    G add(M z)const{
        G g=*this;
        for(M t=z;t;t&=t-1)g.a[ix(t)]|=bit(n);
        g.a[n]=z;++g.n;return g;
    }
    bool extend(int v,M allowed,int left)const{
        M opt=a[v]&allowed;
        if(left==1)return opt;
        allowed&=~a[v];
        for(;opt;opt&=opt-1)if(extend(ix(opt),allowed,left-1))return true;
        return false;
    }
    bool path6()const{
        for(int v=0;v<n;++v)if(extend(v,full()^bit(v),5))return true;
        return false;
    }
    M spread(M t)const{
        M z=t;for(;t;t&=t-1)z|=a[ix(t)];return z;
    }
    M comp(int v,M allowed)const{
        M c=bit(v),f=c;
        while(f){f=spread(f)&allowed&~c;c|=f;}
        return c;
    }
    // Two roamers use this induced graph, including the selected leaf
    // and h when present. The third cop stays at h, limiting replies
    // to the component K of R. Passes and coincident cops are allowed.
    bool win(M K)const{
        M T[24][24],S[24][24],V[24][24];
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            T[i][j]=K&~(a[i]|a[j]|bit(i)|bit(j));
            if(!T[i][j])return true;
        }
        for(;;){
            for(int i=0;i<n;++i)for(int j=0;j<n;++j)S[i][j]=spread(T[i][j])&K;
            for(int i=0;i<n;++i)for(int j=0;j<n;++j){
                M z=S[i][j];
                for(M t=a[i];t&&z;t&=t-1)z&=S[ix(t)][j];
                V[i][j]=z;
            }
            bool changed=false;
            for(int i=0;i<n;++i)for(int j=0;j<n;++j){
                M z=T[i][j]&V[i][j];
                for(M t=a[j];t&&z;t&=t-1)z&=V[i][ix(t)];
                if(!z)return true;
                changed|=z!=T[i][j];T[i][j]=z;
            }
            if(!changed)return false;
        }
    }
};
int qi;M clique;
G Q;
bool inside(int i){return clique&bit(i);}
bool cross(int i,int j){return inside(i)!=inside(j) && pc(clique)>=2;}
M owner(int i,const G& g){return i+6<g.n?bit(i+6):0;}
using Domains=array<vector<M>,8>;
struct Counts{long long prefixes=0,full=0,bare=0,norow=0,paircut=0,open=0;};
Counts stats;
int printed=0;
auto beginTime=chrono::steady_clock::now();
double secs(){return chrono::duration<double>(chrono::steady_clock::now()-beginTime).count();}
void check(){if(secs()>260)throw runtime_error("limit");}

bool rows(const G& g,Domains& dom,bool play,M K){
    M cover=0;
    for(int i=0;i<8;++i){
        int mandatory=0;for(int j=0;j<8;++j)mandatory+=cross(i,j);
        vector<M> keep;
        for(M m:dom[i]){
            // h, the private representative, and compulsory cross edges
            // are distinct neighbors even if the private mark is not in g.
            if(pc(m)+2+mandatory>9)continue;
            M r=m|owner(i,g);
            G gh=g.add(r).add(bit(g.n));
            if(gh.path6() || (play&&gh.win(K)))continue;
            keep.push_back(m);cover|=m;
        }
        dom[i].swap(keep);
        if(dom[i].empty())return false;
    }
    return cover==63;
}
bool supports(const G& g,int i,M m,int j,M l,bool play,M K){
    M r=m|owner(i,g),s=l|owner(j,g);
    for(int edge=cross(i,j);edge<=1;++edge){
        G gh=g.add(r).add(s|(edge?bit(g.n):0)).add(bit(g.n)|bit(g.n+1));
        if(gh.path6() || (play&&gh.win(K)))continue;
        return true;
    }
    return false;
}
bool pairs(const G& g,Domains& dom,bool play,M K){
    bool changed;
    do{
        changed=false;
        for(int i=0;i<8;++i)for(int j=0;j<8;++j)if(i!=j){
            vector<M> keep;
            for(M m:dom[i]){
                bool ok=false;
                for(M l:dom[j])if(supports(g,i,m,j,l,play,K)){ok=true;break;}
                if(ok)keep.push_back(m);
            }
            changed|=keep.size()!=dom[i].size();
            dom[i].swap(keep);
            if(dom[i].empty())return false;
        }
    }while(changed);
    M covered=0;for(auto& L:dom)for(M m:L)covered|=m;
    return covered==63;
}
void search(const G& g,Domains dom,int prev){
    check();++stats.prefixes;
    const bool full=g.n==14;
    M K=0;
    if(full){
        ++stats.full;
        K=g.comp(0,g.full());
        // Every other component has at most four vertices. With h
        // parked the roamers can reposition to whichever component the
        // robber selected, via the connected full graph.
        if(g.win(K)){++stats.bare;return;}
    }
    if(!rows(g,dom,full,K)){++stats.norow;return;}
    if((full||g.n==10) && !pairs(g,dom,full,K)){++stats.paircut;return;}
    if(full){
        ++stats.open;
        if(printed++<6){
            cout<<"UNRESOLVED R qi "<<qi<<" clique "<<clique<<" masks";
            for(int i=0;i<14;++i)cout<<" "<<g.a[i];
            cout<<" domain sizes";for(auto& L:dom)cout<<" "<<L.size();cout<<endl;
        }
        return;
    }
    int i=g.n-6;
    M mark=inside(i)?((clique<<6)&g.full()):0;
    int lower=(i>4&&inside(i-1)==inside(i))?prev:0;
    for(int m=lower;m<64;++m){
        G gp=g.add(M(m)|mark);
        bool cap=true;
        // Every vertex in R requires at least one neighbor among B.
        for(int j=0;j<gp.n;++j)if(pc(gp.a[j])>=9)cap=false;
        if(cap&&!gp.path6())search(gp,dom,m);
    }
}
int main(){
    const int adj[2][10]={{328,580,386,641,224,784,19,28,37,42},
                          {580,268,131,98,448,648,25,52,530,289}};
    for(qi=0;qi<2;++qi){
        Q=G{};Q.n=10;for(int i=0;i<10;++i)Q.a[i]=adj[qi][i];
        if(Q.path6()||Q.win(Q.full()))return 2;
        for(int c: {0,2,3,4,5,6,7,8}){
            Counts total{};int cases=0,rootfail=0;
            for(M onQ=0;onQ<16;++onQ){
                int add=c-pc(onQ);if(add<0 || add>4)continue;
                clique=onQ|((bit(add)-1)<<4);
                bool valid=true;
                for(int i=0;i<4;++i)for(int j=0;j<i;++j){
                    bool actual=Q.a[6+i]&bit(6+j);
                    if(actual!=(inside(i)&&inside(j)))valid=false;
                }
                if(!valid)continue;
                ++cases;stats=Counts{};
                Domains dom;
                for(auto& L:dom)for(M m=0;m<64;++m)L.push_back(m);
                try{search(Q,dom,0);}
                catch(const runtime_error&){
                    cout<<"TIME first incomplete qi,c,onQ "<<qi<<" "<<c<<" "<<onQ<<endl;
                    return 0;
                }
                rootfail+=stats.prefixes==1 && (stats.norow||stats.paircut);
                total.prefixes+=stats.prefixes;total.full+=stats.full;
                total.bare+=stats.bare;total.norow+=stats.norow;
                total.paircut+=stats.paircut;total.open+=stats.open;
            }
            cout<<"qi,c "<<qi<<" "<<c<<" embeddings/root-excluded "<<cases<<" "<<rootfail
                <<" prefixes/full/bare-win/infeasible-row/infeasible-pair/open "
                <<total.prefixes<<" "<<total.full<<" "<<total.bare<<" "<<total.norow
                <<" "<<total.paircut<<" "<<total.open<<endl;
        }
    }
}
'''
cc=shutil.which("g++") or shutil.which("clang++")
if cc:
    with TemporaryDirectory(prefix="paired_rows_") as tmp:
        cpp=Path(tmp)/"test.cpp"
        exe=Path(tmp)/"test"
        cpp.write_text(source)
        subprocess.run([cc,"-std=c++17","-O3",str(cpp),"-o",str(exe)],check=True)
        subprocess.run([str(exe)],timeout=277,check=True)
else:
    print("Native compiler unavailable; no completion cells newly exhausted.")
```
