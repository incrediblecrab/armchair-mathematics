```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Self-contained: no files from another run are needed.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using V=vector<int>;
using F=vector<V>;
using U=uint64_t;
constexpr int H=32;

template<class Fn> void forms(const F& g,int root,Fn emit){
    int cnt[32]={},sz=0;
    for(auto& f:g) ++cnt[f.size()];
    for(int i=1;i<32;++i) if(cnt[i] && (!sz || i*cnt[i]<sz*cnt[sz])) sz=i;
    for(int rev=0;rev<2;++rev){
        F fs=g;
        if(rev) for(auto& f:fs) reverse(f.begin(),f.end());
        int face[65]={},pos[65]={};
        for(int i=0;i<(int)fs.size();++i)
            for(int j=0;j<(int)fs[i].size();++j){
                int d=fs[i][j]; face[H+d]=i; pos[H+d]=j;
            }
        for(int i=0;i<(int)fs.size();++i){
            if(root>=0 ? i!=root : (int)fs[i].size()!=sz) continue;
            for(int s:fs[i]){
                array<int,65> name{};
                int seen=1<<i,next=0;
                V q{s}; F key;
                for(int qi=0;qi<(int)q.size();++qi){
                    int h=q[qi],j=pos[H+h];
                    const V& f=fs[face[H+h]];
                    V part;
                    for(int t=0;t<(int)f.size();++t){
                        int d=f[(j+t)%f.size()];
                        if(!name[H+d]){
                            name[H+d]=++next; name[H-d]=-next;
                            int k=face[H-d];
                            if(!(seen&(1<<k))){seen|=1<<k;q.push_back(-d);}
                        }
                        part.push_back(name[H+d]);
                    }
                    key.push_back(part);
                }
                assert(key.size()==g.size());
                emit(key,name);
            }
        }
    }
}
F canon(const F& g,int root=-1){
    F best;
    forms(g,root,[&](const F& k,const auto&){if(best.empty()||k<best)best=k;});
    return best;
}
struct Inc{
    int o[65],face[65]{},mask[16]{},n=0,m=0;
    Inc(const F& g){
        fill(o,o+65,-1);
        int rot[65]={};
        for(int i=0;i<(int)g.size();++i){
            const auto& f=g[i];
            for(int j=0;j<(int)f.size();++j){
                int d=f[j]; face[H+d]=i; m=max(m,abs(d));
                rot[H+d]=-f[(j+f.size()-1)%f.size()];
            }
        }
        for(auto& f:g) for(int s:f) if(o[H+s]<0){
            int d=s;
            do{assert(o[H+d]<0);o[H+d]=n;d=rot[H+d];}while(d!=s);
            ++n;
        }
        assert(n-m+(int)g.size()==2);
        for(int i=0;i<(int)g.size();++i){
            int used=0;
            for(int d:g[i]){
                int v=o[H+d]; assert(!(used&(1<<v)));
                used|=1<<v;mask[v]|=1<<i;
            }
        }
    }
};
set<F> cores(){
    set<F> level{canon({{1,-2},{2,-3},{3,-1}})};
    for(int nf=4;nf<=7;++nf){
        set<F> next;
        for(auto& g:level){
            Inc I(g);int a=I.m+1,b=a+1,c=b+1;
            for(int i=0;i<(int)g.size();++i){
                const V& f=g[i];
                for(int p=0;p<(int)f.size();++p) for(int q=p;q<(int)f.size();++q){
                    int x=f[p],y=f[q]; F h;
                    for(int j=0;j<(int)g.size();++j) if(i!=j){
                        V r;
                        for(int d:g[j]){
                            if(d==-y)r.push_back(-b);
                            if(d==-x)r.push_back(-a);
                            r.push_back(d);
                        }
                        h.push_back(r);
                    }
                    V left{a},right{b};
                    if(p<q)left.insert(left.end(),f.begin()+p+1,f.begin()+q+1);
                    left.push_back(-c);
                    right.insert(right.end(),f.begin()+q+1,f.end());
                    right.insert(right.end(),f.begin(),f.begin()+p);
                    right.push_back(x);right.push_back(c);
                    h.push_back(left);h.push_back(right);
                    next.insert(canon(h));
                }
            }
        }
        level.swap(next);
        cout<<"cubic "<<nf<<" "<<level.size()<<endl;
    }
    set<F> rooted;
    while(!level.empty()){
        set<F> next;
        for(auto& g:level){
            Inc I(g);
            for(int i=0;i<7;++i)if(g[i].size()<=4)rooted.insert(canon(g,i));
            for(int e=1;e<=I.m;++e){
                int u=I.o[H+e],v=I.o[H-e];
                if(min(g[I.face[H+e]].size(),g[I.face[H-e]].size())<=2)continue;
                if(__builtin_popcount(I.mask[u]&I.mask[v])!=2)continue;
                F h=g;
                for(auto& f:h)f.erase(remove_if(f.begin(),f.end(),[&](int d){return abs(d)==e;}),f.end());
                next.insert(canon(h));
            }
        }
        level.swap(next);
    }
    return rooted;
}

int triples[35],tid[128]; U reach[10][35];
void palette(){
    int n=0;
    for(int a=0;a<128;++a)if(__builtin_popcount((unsigned)a)==3){triples[n]=a;tid[a]=n++;}
    assert(n==35);
    // Compute endpoint relations by walks, independently check the overlap formula.
    for(int a=0;a<n;++a)reach[0][a]=U(1)<<a;
    for(int l=1;l<=9;++l)for(int a=0;a<35;++a){
        for(int b=0;b<35;++b)if(!(triples[a]&triples[b]))reach[l][a]|=reach[l-1][b];
        for(int b=0;b<35;++b){
            int c=__builtin_popcount((unsigned)(triples[a]&triples[b]));
            assert(((reach[l][a]>>b)&1)==(l%2 ? c<=l/2 : c>=3-l/2));
        }
    }
}

long long raw=0,orb=0,simple=0,valid=0,good[3]{},bad[3]{},hist[16]{},rimHist[5]{};
long long nodes=0,maxnodes[3]{};
int failuresPrinted=0;
struct Run{
    const F& g; Inc I; int id,m,L[16]{},D[7],a[16],b[16],x[16],y[16];
    set<V> perms; V cuts;
    Run(const F& fs,int id):g(fs),I(g),id(id),m(I.m){
        for(int f=0;f<7;++f)D[f]=(f?9:4)-(int)g[f].size();
        for(int e=1;e<=m;++e){
            a[e]=I.face[H+e];b[e]=I.face[H-e];x[e]=I.o[H+e];y[e]=I.o[H-e];
            assert(a[e]!=b[e] && x[e]!=y[e]);
        }
        forms(g,0,[&](const F& k,const auto& nm){
            if(k!=g)return;
            V p(m+1);for(int e=1;e<=m;++e)p[e]=abs(nm[H+e]);
            perms.insert(p);
        });
        V p(m+1);iota(p.begin(),p.end(),0);assert(perms.count(p));
        for(int s=2;s<128;s+=2){
            int t=__builtin_popcount((unsigned)s);
            if(t!=3 && t!=5)continue;
            int mask=0;for(int e=1;e<=m;++e)if(((s>>a[e])^(s>>b[e]))&1)mask|=1<<e;
            cuts.push_back(mask);
        }
    }
    using Dom=array<U,24>;
    vector<pair<int,int>> adj[24];
    int color[24]{};
    bool colorable(unsigned todo,const Dom& dom){
        ++nodes;
        if(!todo)return true;
        int v=-1,sz=36;
        for(auto z=todo;z;z&=z-1){
            int u=__builtin_ctz(z),s=__builtin_popcountll(dom[u]);
            if(s<sz){v=u;sz=s;if(s==1)break;}
        }
        todo^=1u<<v;
        for(U opts=dom[v];opts;opts&=opts-1){
            int c=__builtin_ctzll(opts);
            Dom d=dom;bool ok=true;
            for(auto [u,l]:adj[v])if(todo&(1u<<u)){
                d[u]&=reach[l][c];if(!d[u]){ok=false;break;}
            }
            if(ok){color[v]=c;if(colorable(todo,d))return true;}
        }
        return false;
    }
    void test(){
        ++raw;
        for(auto& p:perms)for(int e=1;e<=m;++e){
            if(L[e]<L[p[e]])break;
            if(L[e]>L[p[e]])return;
        }
        ++orb;
        for(int e=1;e<=m;++e)if(L[e]==1)for(int h=1;h<e;++h)
            if(L[h]==1 && ((x[e]==x[h]&&y[e]==y[h])||(x[e]==y[h]&&y[e]==x[h])))return;
        ++simple;
        for(int cut:cuts){
            int sum=0;
            for(int z=cut;z && sum<9;z&=z-1)sum+=L[__builtin_ctz((unsigned)z)];
            if(sum<9)return;
        }
        ++valid;++hist[m];++rimHist[g[0].size()];
        V paths[16],rim;int n=I.n,ne=0;
        for(int e=1;e<=m;++e){
            paths[e].push_back(x[e]);
            for(int j=1;j<L[e];++j)paths[e].push_back(n++);
            paths[e].push_back(y[e]);ne+=L[e];
        }
        assert(n==24&&ne==29);
        for(int d:g[0]){
            const V& p=paths[abs(d)];
            for(int j=0;j<L[abs(d)];++j)rim.push_back(d>0?p[j]:p[p.size()-1-j]);
        }
        assert(rim.size()==4 && set<int>(rim.begin(),rim.end()).size()==4);
        for(auto& h:adj)h.clear();
        unsigned active=(1u<<I.n)-1;
        auto link=[&](int u,int v,int l){
            if(l<6){adj[u].emplace_back(v,l);adj[v].emplace_back(u,l);}
        };
        for(int i=0;i<4;++i){active|=1u<<rim[i];link(rim[i],rim[(i+1)%4],1);}
        for(int e=1;e<=m;++e)if(a[e] && b[e])link(x[e],y[e],L[e]);
        for(int law=0;law<3;++law){
            Dom dom;dom.fill((U(1)<<35)-1);
            int bc[4]={7,56,law==1?67:7,law==2?88:56};
            for(int i=0;i<4;++i)dom[rim[i]]=U(1)<<tid[bc[i]];
            long long before=nodes;
            if(!colorable(active,dom)){
                ++bad[law];
                if(failuresPrinted++<5){
                    cout<<"FAILED core "<<id<<" law "<<law<<" rim";
                    for(int v:rim)cout<<" "<<v;
                    cout<<" paths";
                    for(int e=1;e<=m;++e){cout<<" [";for(int v:paths[e])cout<<v<<",";cout<<"]";}
                    cout<<endl;
                }
                continue;
            }
            maxnodes[law]=max(maxnodes[law],nodes-before);
            for(int e=1;e<=m;++e)if(a[e] && b[e]){
                const auto& p=paths[e];
                for(int j=1;j<L[e];++j){
                    U opts=reach[1][color[p[j-1]]] & reach[L[e]-j][color[p.back()]];
                    assert(opts);color[p[j]]=__builtin_ctzll(opts);
                }
            }
            for(int j=0;j<n;++j)assert(__builtin_popcount((unsigned)triples[color[j]])==3);
            for(int e=1;e<=m;++e)for(int j=1;j<=L[e];++j)
                assert(!(triples[color[paths[e][j-1]]]&triples[color[paths[e][j]]]));
            for(int i=0;i<4;++i)assert(triples[color[rim[i]]]==bc[i]);
            for(int i=0;i<2;++i)
                assert(__builtin_popcount((unsigned)(bc[i]&bc[i+2]))==3-(law==i+1));
            ++good[law];
        }
    }
    void lengths(){
        int free[7]{};
        for(int e=1;e<=m;++e)if(!L[e]){++free[a[e]];++free[b[e]];}
        int f=-1,best=100000;
        for(int i=0;i<7;++i){
            if(D[i]<0 || (!free[i] && D[i]))return;
            if(!free[i])continue;
            int cost=1;
            for(int j=1;j<free[i];++j)cost=cost*(D[i]+j)/j;
            if(cost<best){best=cost;f=i;}
        }
        if(f<0){test();return;}
        int e=0,t=-1;
        for(int h=1;h<=m;++h)if(!L[h]&&(a[h]==f||b[h]==f)){
            int u=a[h]+b[h]-f;
            if(!e||D[u]<D[t]){e=h;t=u;}
        }
        int lo=max(free[f]==1?D[f]:0,free[t]==1?D[t]:0),hi=min(D[f],D[t]);
        for(int z=lo;z<=hi;++z){
            D[f]-=z;D[t]-=z;L[e]=z+1;
            lengths();
            D[f]+=z;D[t]+=z;L[e]=0;
        }
    }
};
int main(){
    palette();
    auto gs=cores();
    cout<<"rim-marked cores "<<gs.size()<<endl;
    assert(gs.size()==6649);
    int id=0;
    for(auto& g:gs){Run r(g,id++);r.lengths();
        if(id%1500==0)cout<<"processed "<<id<<" disks "<<valid<<endl;
    }
    cout<<"positive length vectors "<<raw<<" orbits "<<orb<<" simple "<<simple<<" odd-girth 9 "<<valid<<endl;
    for(int m=7;m<=15;++m)cout<<"edges "<<m<<" admissible "<<hist[m]<<endl;
    for(int d=2;d<=4;++d)cout<<"suppressed rim "<<d<<" admissible "<<rimHist[d]<<endl;
    for(int l=0;l<3;++l)cout<<"law "<<l<<" verified "<<good[l]<<" failures "<<bad[l]<<" max successful search nodes "<<maxnodes[l]<<endl;
}
'''
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
print("compiler", cc, flush=True)
if cc:
    with tempfile.TemporaryDirectory() as td:
        w = Path(td)
        (w/"disk.cpp").write_text(src)
        subprocess.run([cc,"-std=c++17","-O2","disk.cpp","-o","disk"],cwd=w,check=True)
        subprocess.run([str(w/"disk")],cwd=w,check=True)
```
