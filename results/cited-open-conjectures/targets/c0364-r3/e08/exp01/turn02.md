```python
from pathlib import Path
import subprocess, shutil
from collections import Counter

w = Path("/tmp/ktt_conjugates_opnu83z_")
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;

struct DS {
    vector<int> p;
    DS(int n):p(n){iota(p.begin(),p.end(),0);}
    int find(int a){return p[a]==a?a:p[a]=find(p[a]);}
    bool join(int a,int b){a=find(a);b=find(b);if(a==b)return false;p[a]=b;return true;}
};
struct Graph {
    vector<vector<int>> g; vector<int> num,low,st,comp; int tim=0,cc=0;
    Graph(int n):g(n),num(n),low(n),comp(n,-1){}
    void arc(int a,int b){g[a].push_back(b);}
    void both(int a,int b){if(a!=b){arc(a,b);arc(b,a);}}
    void visit(int v){
        low[v]=num[v]=++tim;st.push_back(v);
        for(int u:g[v]){
            if(!num[u]){visit(u);low[v]=min(low[v],low[u]);}
            else if(comp[u]<0)low[v]=min(low[v],num[u]);
        }
        if(low[v]==num[v]){
            while(true){int u=st.back();st.pop_back();comp[u]=cc;if(u==v)break;}
            ++cc;
        }
    }
    void run(){for(int i=0;i<(int)g.size();++i)if(!num[i])visit(i);}
};
struct Rh {array<int,4> v; array<pair<int,int>,4> arcs;};
struct Grid {
    int n,P,D=0; vector<int> in; vector<pair<int,int>> edge;
    vector<Rh> rh; map<pair<int,int>,int> lookup;
    static int id(int i,int j){return j*(j+1)/2+i;}
    int directed(int a,int b){
        pair<int,int> key={a,b};auto it=lookup.find(key);
        if(it!=lookup.end())return it->second;
        int e=edge.size();edge.push_back(key);lookup[key]=e;return e;
    }
    Grid(int n):n(n),P(id(n,n)+1),in(P,-1){
        for(int j=0;j<=n;j++)for(int i=0;i<=j;i++){
            if(0<i&&i<j&&j<n)in[id(i,j)]=D++;
            const int dirs[3][4]={{1,0,1,1},{1,1,0,1},{0,1,-1,0}};
            auto valid=[&](int a,int b){return 0<=a&&a<=b&&b<=n;};
            for(auto& uv:dirs){
                int u=uv[0],y=uv[1],v=uv[2],z=uv[3];
                if(!valid(i+u,j+y)||!valid(i+v,j+z)||!valid(i+u+v,j+y+z))continue;
                int a=id(i,j),b=id(i+u,j+y),c=id(i+v,j+z),d=id(i+u+v,j+y+z);
                Rh R;R.v={b,c,a,d};
                // Each arc means the directed edge variation on its left is <= the right.
                R.arcs={make_pair(directed(c,d),directed(a,b)),
                        make_pair(directed(b,a),directed(d,c)),
                        make_pair(directed(b,d),directed(a,c)),
                        make_pair(directed(c,a),directed(d,b))};
                rh.push_back(R);
            }
        }
        assert((int)rh.size()==3*n*(n-1)/2);
    }
};
int inv[1009];
int certified_rank(const Grid& g,const vector<int>& tight,const vector<char>& forced){
    const int D=g.D;vector<vector<int>> piv(D);int rank=0;
    for(int z=0;z<(int)tight.size();++z)if(forced[z]){
        vector<int>x(D);
        auto v=g.rh[tight[z]].v;
        for(int j=0;j<4;j++)if(g.in[v[j]]>=0)x[g.in[v[j]]]+=(j<2?1:1008);
        for(int j=0;j<D;j++){
            x[j]%=1009;if(!x[j])continue;
            if(piv[j].empty()){
                int f=inv[x[j]];
                for(int l=j;l<D;l++)x[l]=x[l]*f%1009;
                piv[j]=move(x);++rank;break;
            }
            int f=1009-x[j];
            for(int l=j+1;l<D;l++)x[l]=(x[l]+f*piv[j][l])%1009;
        }
    }
    return rank;
}
pair<int,int> bound(const Grid& g,const vector<int>& t,const vector<int>& pins){
    DS pot(g.P);for(int i=0;i<g.P;i++)if(g.in[i]<0)pot.join(i,0);
    for(int i:pins)pot.join(i,0);
    int E=g.edge.size(),Z=E;vector<char>forced(t.size());
    while(true){
        Graph G(E+1);
        map<pair<int,int>,int> repr;
        for(int e=0;e<E;e++){
            auto [a,b]=g.edge[e];a=pot.find(a);b=pot.find(b);
            if(a==b)G.both(e,Z);
            else {auto [it,fresh]=repr.emplace(make_pair(a,b),e);if(!fresh)G.both(e,it->second);}
        }
        for(int s=0;s<(int)t.size();s++)for(auto [a,b]:g.rh[t[s]].arcs){
            G.arc(a,b);if(forced[s])G.arc(b,a);
        }
        G.run();bool change=false;
        for(int s=0;s<(int)t.size();s++)if(!forced[s])
            for(auto [a,b]:g.rh[t[s]].arcs)if(G.comp[a]==G.comp[b]){
                forced[s]=true;change=true;break;
            }
        for(int e=0;e<E;e++)if(G.comp[e]==G.comp[Z]){
            auto [a,b]=g.edge[e];change|=pot.join(a,b);
        }
        if(!change)break;
    }
    // A pin section loses only known lineality: subtract a combination of the
    // base-hive differences to zero the pins. Tight normals kill those differences.
    return {g.D-certified_rank(g,t,forced),count(forced.begin(),forced.end(),1)};
}
int main(){
    inv[1]=1;for(int j=2;j<1009;j++)inv[j]=1009-(1009/j)*inv[1009%j]%1009;
    ifstream f("groups.txt");ofstream out("dimensions.txt");
    int id,mult;string s,mu,aa,vv;uint64_t t[3];
    map<int,Grid> grids;
    map<string,pair<int,int>> cache;
    while(f>>id>>mult>>s>>mu>>aa>>vv>>t[0]>>t[1]>>t[2]){
        int n=s.size()/2;
        if(!grids.count(n))grids.emplace(n,Grid(n));
        auto& g=grids.at(n);vector<vector<int>> H(3,vector<int>(g.P));
        for(int l=0;l<3;l++){
            vector<int> content(n);
            for(int r=0;r<n;r++){
                int a=s[2*r]-'0',v=s[2*r+1]-'0';
                vector<int>x(n+1);for(int k=a;k<v;k++){
                    int j=t[l]&15;t[l]>>=4;assert(0<j&&j<=r+1);++x[j];++content[j-1];
                }
                int sum=a;
                for(int i=0;i<=r+1;i++){
                    sum+=x[i];
                    H[l][g.id(i,r+1)]=sum+H[l][g.id(min(i,r),r)];
                }
            }
            assert(t[l]==0);
            for(int i=0;i<n;i++)assert(content[i]==(i<(int)mu.size()?mu[i]-'0':0));
        }
        vector<int> pins,tight;int u=0,v=0;
        for(int i=0;i<g.P;i++){
            int a=H[1][i]-H[0][i],b=H[2][i]-H[0][i];
            if(pins.empty()&&(a||b)){pins.push_back(i);u=a;v=b;}
            else if(pins.size()==1&&a*v!=b*u){pins.push_back(i);break;}
        }
        assert(!pins.empty());int k=pins.size(),edges=0,endpoints=0,mid=-1;
        if(k==1){
            int p=pins[0];vector<pair<int,int>> order;
            for(int l=0;l<3;l++)order.emplace_back(H[l][p],l);
            sort(order.begin(),order.end());mid=order[1].second;
            assert(order[0].first+order[2].first==2*order[1].first);
        }
        string key(3+(g.rh.size()+7)/8,0);
        key[0]=n;key[1]=pins[0];key[2]=(k==2?pins[1]:0);
        for(int z=0;z<(int)g.rh.size();z++){
            auto p=g.rh[z].v;int mask=0;
            for(int l=0;l<3;l++){
                int slack=H[l][p[0]]+H[l][p[1]]-H[l][p[2]]-H[l][p[3]];
                assert(slack>=0);if(slack)mask|=1<<l;
            }
            if(!mask){tight.push_back(z);key[3+z/8]|=1<<(z%8);}
            if(mask==1||mask==2||mask==4)edges|=mask;
            if(mask==3||mask==5||mask==6)endpoints|=7^mask;
        }
        auto it=cache.find(key);
        if(it==cache.end())it=cache.emplace(key,bound(g,tight,pins)).first;
        auto [upper,nforced]=it->second;
        assert(upper>=k);
        bool hull=(k==2?edges==7:endpoints==(7^(1<<mid)));
        out<<id<<' '<<mult<<' '<<n<<' '<<k<<' '<<upper<<' '<<hull<<' '
           <<tight.size()<<' '<<nforced<<' '<<pins[0]<<' '<<(k==2?pins[1]:-1)<<'\n';
    }
    cout<<"distinct tight-pattern/pin systems "<<cache.size()<<endl;
}
'''
(w/"dim.cpp").write_text(src)
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","dim.cpp","-o","dim"],cwd=w,check=True)
subprocess.run([str(w/"dim")],cwd=w,check=True,timeout=275)
rows=[tuple(map(int,z.split())) for z in (w/"dimensions.txt").read_text().splitlines()]
assert len(rows)==65599 and sum(r[1] for r in rows)==462132
G,I=Counter(),Counter()
for gid,m,n,k,d,h,*_ in rows:
    G[k,d,h]+=1; I[k,d,h]+=m
print("(base dimension, certified dimension upper bound, all hull supports present): (groups, instances)")
for key in sorted(G): print(key,(G[key],I[key]))
print("first unresolved IDs", [r[0] for r in rows if r[3]!=r[4] or not r[5]][:30])
```
