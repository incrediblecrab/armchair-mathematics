```python
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <memory>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using A=array<int,8>;
using T=array<int,3>;
using U=uint32_t;
using Clock=chrono::steady_clock;
int nb[8];
int bit(int x){return __builtin_ctz(unsigned(x));}
int c2(int x){return x<2?0:x*(x-1)/2;}
template<class K>struct Hash{size_t operator()(const K& x)const noexcept{
    uint64_t z=17;for(int a:x)z=z*1000003+a;return z;
}};
struct DFA{
    int ell,n,w[48]={},row[48][48]={},root;
    T total;
    vector<U> bad[2],future[2];
    vector<T> t;
    unordered_map<T,int,Hash<T>> canon;
    Clock::time_point dl;
    long long vis=0;
    DFA(int e,T sz,Clock::time_point end):ell(e),n(sz[0]+sz[1]+sz[2]),total(sz),dl(end){
        t.resize(2);
        for(int s=0;s<2;++s){
            int q=total[1-s]+total[2];
            if(q!=ell-1)continue;
            int lim=1<<q;bad[s].resize(lim);future[s].resize(q+1);
            for(int k=0;k<=q;++k)future[s][k]=(lim-1)^((1<<k)-1);
            for(int g=0;g<=q;++g){
                int r=g+1,mask=0;
                for(int h:{ell+1,ell+2}){
                    int j=h-r;
                    if(j>=1&&j<=ell&&j!=r)mask|=1<<(j-1-(j>r));
                }
                for(int i=0;i<lim;++i)if(!(i&mask))bad[s][i]|=1u<<g;
            }
        }
        root=rec(0,T{},0,0,0,0);canon.clear();canon.rehash(0);
    }
    int rec(int p,T cnt,U g0,U g1,U r0,U r1){
        if((++vis&1048575)==0&&Clock::now()>dl)throw runtime_error("time limit");
        U gaps[]={g0,g1},rs[]={r0,r1};
        for(int s=0;s<2;++s)if(!bad[s].empty()){
            int k=p-cnt[s];
            U can=rs[s]|(cnt[1-s]<total[1-s]?future[s][k]:0u);
            U z=bad[s][can];
            if((z&gaps[s])||(cnt[s]<total[s]&&!((~z)&((1u<<ell)-1)&(~0u<<k))))return 0;
        }
        if(p==n)return 1;
        T ch{};
        for(int a=0;a<3;++a)if(cnt[a]<total[a]){
            int col=1;bool ok=true;
            for(int i=p-1;i>=0;--i){
                row[p+1][i]=row[p][i];
                if(w[i]+a==1)continue;
                int L=1+col,R=1+max(1,row[p][i]);
                if(L>=ell){ok=false;break;}
                row[p+1][i]=max(row[p][i],L);col=max(col,R);
            }
            if(!ok)continue;
            row[p+1][p]=0;w[p]=a;
            U G=g0,H=g1,I=r0,J=r1;
            if(a==0){G|=1u<<(p-cnt[0]);J|=1u<<(p-cnt[1]);}
            if(a==1){H|=1u<<(p-cnt[1]);I|=1u<<(p-cnt[0]);}
            ++cnt[a];ch[a]=rec(p+1,cnt,G,H,I,J);--cnt[a];
        }
        if(ch==T{})return 0;
        auto [it,ins]=canon.emplace(ch,int(t.size()));if(ins)t.push_back(ch);
        return it->second;
    }
};
struct Graph{
    vector<A> t=vector<A>(2);
    int root=0;
    double logwords()const{
        vector<double> cnt(t.size());cnt[1]=1;
        for(int i=2;i<int(t.size());++i)for(int z:t[i])cnt[i]+=cnt[z];
        return cnt[root];
    }
};
struct Product{
    const Graph& base;
    const DFA& d;
    const A& symbol;
    Graph out;
    unordered_map<uint64_t,int> memo;
    unordered_map<A,int,Hash<A>> canon;
    Clock::time_point end;
    int limit;
    Product(const Graph& b,const DFA& d,const A& a,Clock::time_point dl,int cap):
        base(b),d(d),symbol(a),end(dl),limit(cap){}
    int visit(int u,int v){
        if(!u||!v)return 0;
        if(u==1)return v==1;
        uint64_t key=uint64_t(u)<<32|unsigned(v);
        auto it=memo.find(key);if(it!=memo.end())return it->second;
        if((memo.size()&65535)==0){
            if(Clock::now()>end)throw runtime_error("time limit");
            if(int(memo.size())>=limit||out.t.size()>1200000)throw runtime_error("product cap");
        }
        A a{};
        for(int i=0;i<8;++i)if(base.t[u][i]){
            int z=symbol[i]<0?v:d.t[v][symbol[i]];
            a[i]=visit(base.t[u][i],z);
        }
        int k=0;
        if(a!=A{}){
            auto [j,ins]=canon.emplace(a,int(out.t.size()));
            if(ins)out.t.push_back(a);k=j->second;
        }
        memo[key]=k;return k;
    }
};
int red(const A& x){
    int z=0;for(int a=0;a<8;++a)for(int b=0;b<a;++b)if(!(nb[a]>>b&1))z+=x[a]*x[b];return z;
}
struct Lattice{
    A mult,dx;
    int S=1,n,m,ell,slack;
    vector<unsigned char> pass;
    vector<array<signed char,8>> cost;
    vector<int> F,G;
    Lattice(int m):n(5*m+3),m(m),ell(2*m+2),slack(5*m*m+5*m+2-c2(3*m+3)){
        for(int a=0;a<8;++a){mult[a]=(a==0||a==3||a==6)?1:m;dx[a]=S;S*=mult[a]+1;}
        pass.resize(S);cost.resize(S);F.assign(S,100);G.assign(S,100);
        for(int id=0;id<S;++id){
            A x,y,dl={},dr={};int p=0;
            for(int a=0;a<8;++a){x[a]=id/dx[a]%(mult[a]+1);p+=x[a];y[a]=mult[a]-x[a];}
            if(x[6]>x[0])continue;
            if(max(0,red(x)-c2(min(n-2*m,p-m)))+max(0,red(y)-c2(min(n-2*m,n-p-m)))>slack)continue;
            int sz[256]={};bool ok=true;
            for(int u=1;u<256;++u)sz[u]=sz[u&(u-1)]+x[bit(u)];
            for(int u=1;u<256&&ok;++u)if(sz[u]>m){
                int z=0;for(int b=0;b<8;++b)z+=y[b]*max(0,sz[u&nb[b]]-m);
                if(z>m*(sz[u]-m))ok=false;
            }
            if(!ok)continue;
            pass[id]=1;
            for(int a=0;a<8;++a)for(int b=0;b<8;++b)if(nb[a]>>b&1){dl[a]+=x[b];dr[a]+=y[b];}
            for(int a=0;a<8;++a)if(y[a]){
                int rl=0,cl=0,rc=min({m,p,n-1-p}),cc=min({m,p,n-p});
                for(int s=1;s<=m;++s){
                    int ra=0,ca=0;
                    for(int b=0;b<8;++b)if(nb[a]>>b&1){
                        if(dl[b]>=s)ra+=y[b]-(b==a);
                        if(dr[b]-1>=s-1)ca+=x[b];
                    }
                    rl=max(rl,rc-s+1-ra);cl=max(cl,cc-s+1-ca);
                }
                cost[id][a]=rl+cl;
            }else cost[id][a]=-1;
        }
        F[0]=G.back()=0;
        for(int i=0;i<S;++i)if(pass[i]&&F[i]<=slack)
            for(int a=0;a<8;++a)if(cost[i][a]>=0&&pass[i+dx[a]])F[i+dx[a]]=min(F[i+dx[a]],F[i]+cost[i][a]);
        for(int i=S-2;i>=0;--i)if(pass[i])
            for(int a=0;a<8;++a)if(cost[i][a]>=0)G[i]=min(G[i],G[i+dx[a]]+cost[i][a]);
    }
    Graph graph(int first,int last){
        Graph g;vector<int> id(size_t(S)*(slack+1),0);
        auto at=[&](int i,int spent)->int&{return id[size_t(i)*(slack+1)+spent];};
        for(int s=0;s<=slack;++s)at(S-1,s)=1;
        unordered_map<A,int,Hash<A>> canon;
        for(int i=S-2;i>=0;--i)if(pass[i]&&F[i]+G[i]<=slack){
            for(int s=F[i];s+G[i]<=slack;++s){
                A c{};
                for(int a=0;a<8;++a)if(cost[i][a]>=0&&s+cost[i][a]<=slack){
                    if(i==0&&first>=0&&a!=first)continue;
                    if(i+dx[a]==S-1&&last>=0&&a!=last)continue;
                    c[a]=at(i+dx[a],s+cost[i][a]);
                }
                if(c!=A{}){
                    auto [it,ins]=canon.emplace(c,int(g.t.size()));
                    if(ins)g.t.push_back(c);at(i,s)=it->second;
                }
            }
        }
        g.root=at(0,0);return g;
    }
};
struct Spec{int x,y,z;T size;A map;};
void run(int m,int seconds){
    auto start=Clock::now(),end=start+chrono::seconds(seconds);
    auto sec=[&](){return chrono::duration<double>(Clock::now()-start).count();};
    Lattice l(m);
    // All distinct ternary projections that are unions of two overlapping
    // blue type-cliques, treating every edge between their differences as red.
    vector<int> qs;
    for(int q=1;q<256;++q){
        bool ok=true;for(int a=0;a<8;++a)if((q>>a&1)&&(q&~nb[a]))ok=false;
        if(ok)qs.push_back(q);
    }
    vector<Spec> use;
    for(int u:qs)for(int v:qs)if(u<v&&(u&v)&&(u&~v)&&(v&~u)){
        int x=u&~v,y=v&~u,z=u&v;A h;T size{};
        for(int a=0;a<8;++a){
            h[a]=(x>>a&1)?0:(y>>a&1)?1:(z>>a&1)?2:-1;
            if(h[a]>=0)size[h[a]]+=l.mult[a];
        }
        if(size[0]>size[1]){
            swap(size[0],size[1]);swap(x,y);
            for(int &a:h)if(a==0||a==1)a=1-a;
        }
        if(size[0]+size[1]+size[2]<l.ell||size[1]>m+1)continue;
        if(size[2]+size[1]<l.ell-1)continue;
        use.push_back({x,y,z,size,h});
    }
    // Smaller language first; within a tier, alternate the parts of the cycle.
    sort(use.begin(),use.end(),[&](const Spec& a,const Spec& b){
        auto tier=[&](const Spec& s){
            if(s.size[0]==1&&s.size[1]==1)return 0;
            if(s.size[0]==1)return 1;
            if(s.size[2]==m+1)return 2;
            return 3;
        };
        return make_pair(tier(a),a.x|a.y|a.z)<make_pair(tier(b),b.x|b.y|b.z);
    });
    map<T,unique_ptr<DFA>> cache;
    int exhausted=0,open=0;
    cout<<"m "<<m<<" projections "<<use.size()<<endl;
    // Partition by actual extreme letters; unlike reversal, this does not
    // identify the two AP orientations. The lattice already uses 0 before 6.
    for(int first:{0,3,5,4,2,1,7})for(int last:{6,3,1,2,4,5,7}){
        if(Clock::now()>end){cout<<"m "<<m<<" time limit closed "<<exhausted<<" open "<<open<<endl;return;}
        Graph g=l.graph(first,last);
        if(!g.root){++exhausted;continue;}
        int joined=0,skips=0;
        for(auto &s:use){
            if(!cache.count(s.size))cache[s.size]=make_unique<DFA>(l.ell,s.size,end);
            Product p(g,*cache[s.size],s.map,end,900000);
            try{p.out.root=p.visit(g.root,p.d.root);}
            catch(const runtime_error& e){
                if(string(e.what())!="product cap")throw;
                ++skips;continue;
            }
            g=move(p.out);++joined;
            if(!g.root)break;
        }
        if(!g.root)++exhausted;else ++open;
        cout<<"m "<<m<<" ends "<<first<<","<<last<<" projections joined "<<joined<<" skipped "<<skips
            <<" DFA states "<<g.t.size()<<" remaining words "<<g.logwords()<<" t "<<sec()<<endl;
    }
    cout<<"m "<<m<<" projection-only closed end pairs "<<exhausted<<" open "<<open<<endl;
}
int main(){
    for(int a=0;a<8;++a)for(int b=0;b<8;++b){int d=(a-b+8)%8;if(d<3||d>5)nb[a]|=1<<b;}
    for(auto [m,s]:{pair<int,int>{6,44},{7,213}}){
        try{run(m,s);}catch(const runtime_error& e){cout<<"m "<<m<<" INCOMPLETE "<<e.what()<<endl;}
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d)/"corridor_join")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-x","c++","-","-std=c++17","-O3","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
