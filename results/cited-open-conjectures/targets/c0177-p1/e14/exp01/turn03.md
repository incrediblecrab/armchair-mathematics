```python
from pathlib import Path
import json, subprocess
from collections import Counter

caps = json.loads(Path("strip_caps.json").read_text())
Path("caps.dat").write_text("".join(
    f"{n} {len(E)} " + " ".join(f"{u} {v}" for u,v in E) + "\n" for n,E in caps))
Path("strip.hpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using V=vector<int>;
constexpr int P=18, M=P*P*P*P*P;
int pw[6]={1,P,P*P,P*P*P,P*P*P*P,M};
int aa[P],bb[P],dd[P],id[4][4][2], radius_[4]={1,1,2,3};
vector<pair<int,int>> move_[P][P];
bool match_[P][P];
vector<array<int,5>> perms;
void init(){
    int z=0;
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)
        for(int d=(a==3||b==3);d<2;d++){
            aa[z]=a;bb[z]=b;dd[z]=d;id[a][b][d]=z++;
        }
    assert(z==P);
    for(int t=0;t<P;t++)for(int u=0;u<P;u++)
        match_[t][u]=(aa[t]==bb[u]&&bb[t]==aa[u]&&
                      dd[t]+dd[u]-(aa[t]==3)-(bb[t]==3)<=1);
    for(int t=0;t<P;t++)for(int u=0;u<P;u++){
        int a=aa[t],x=bb[t],c=aa[u],y=bb[u];
        if(x==y) continue;
        for(int h=0;h<4;h++)for(int k=0;k<4;k++){
            if(h==x||k==y)continue;
            int dc=(a==3)+(x==3)+(y==3)+(c==3)+(h==3)+(k==3);
            int cx=(a==2)+(x==2)+(y==2)+(h==2);
            int cy=(c==2)+(y==2)+(x==2)+(k==2);
            if(dc>1||cx>1||cy>1)continue;
            int dx=(a==3)+(x==3)+(y==3)+(h==3);
            int dy=(c==3)+(y==3)+(x==3)+(k==3);
            if(dd[t]+dx-(a==3)-(x==3)>1 || dd[u]+dy-(c==3)-(y==3)>1) continue;
            move_[t][u].push_back({id[x][h][dx],id[y][k][dy]});
        }
    }
    array<int,5> p={0,1,2,3,4};
    do{perms.push_back(p);}while(next_permutation(p.begin(),p.end()));
}
struct Cap{int n; vector<pair<int,int>> E;};
vector<Cap> readcaps(){
    vector<Cap> C; ifstream f("caps.dat");int n,m;
    while(f>>n>>m){Cap c{n,{}};while(m--){int u,v;f>>u>>v;c.E.push_back({u,v});}C.push_back(c);}
    return C;
}
int stamp[M],epoch=0;
struct Gen{
    int n,N,p[5],dist[24][24]{},col[24]{},order[24]{},flow[24][4]{};
    int wt[24][24]{};
    V adj[24], ans;
    void rec(int t){
        if(t==N){
            int s=0;
            for(int i=0;i<5;i++){
                int a=col[p[i]],b=col[n+i],d=(a==3);
                for(int v:adj[p[i]])d+=(col[v]==3);
                assert(d<=1);
                s+=pw[i]*id[a][b][d];
            }
            if(stamp[s]!=epoch){stamp[s]=epoch;ans.push_back(s);}
            return;
        }
        int v=order[t];
        for(int a=0;a<4;a++)if(!flow[v][a]){
            col[v]=a;
            for(int k=t+1;k<N;k++)if(wt[t][k]<=radius_[a])flow[order[k]][a]++;
            rec(t+1);
            for(int k=t+1;k<N;k++)if(wt[t][k]<=radius_[a])flow[order[k]][a]--;
        }
    }
    V run(const Cap& cap){
        ++epoch;n=cap.n;N=n+5;
        auto edge=[&](int a,int b){adj[a].push_back(b);adj[b].push_back(a);};
        for(auto e:cap.E)edge(e.first,e.second);
        int j=0;
        for(int i=0;i<n;i++)if(adj[i].size()==2){p[j]=i;edge(i,n+j);j++;}
        assert(j==5);
        for(int i=0;i<N;i++)for(int k=0;k<N;k++)dist[i][k]=(i==k?0:99);
        for(int i=0;i<N;i++)for(int k:adj[i])dist[i][k]=1;
        for(int k=0;k<N;k++)for(int i=0;i<N;i++)for(int j=0;j<N;j++)
            dist[i][j]=min(dist[i][j],dist[i][k]+dist[k][j]);
        bool used[24]={};
        for(int t=0;t<N;t++){
            int best=-1,score=-1;
            for(int v=0;v<N;v++)if(!used[v]){
                int s=0;
                for(int i=0;i<t;i++){int d=dist[v][order[i]];s+=(d==1?100:d==2?30:d==3?7:0);}
                s=10*s+int(adj[v].size());
                if(s>score){best=v;score=s;}
            }
            order[t]=best;used[best]=1;
        }
        for(int t=0;t<N;t++)for(int k=0;k<N;k++)wt[t][k]=dist[order[t]][order[k]];
        rec(0);sort(ans.begin(),ans.end());return std::move(ans);
    }
};
V step(const V& S,int i,int j){
    ++epoch;V out;
    for(int s:S){
        int t=s/pw[i]%P,u=s/pw[j]%P,base=s-t*pw[i]-u*pw[j];
        for(auto [v,w]:move_[t][u]){
            int k=base+v*pw[i]+w*pw[j];
            if(stamp[k]!=epoch){stamp[k]=epoch;out.push_back(k);}
        }
    }
    sort(out.begin(),out.end());return out;
}
int permstate(int s,const array<int,5>& p){
    int a=0;
    for(int j=0;j<5;j++){a+=(s%P)*pw[p[j]];s/=P;}
    return a;
}
''')
Path("trial.cpp").write_text(r'''
#include "strip.hpp"
int main(){
    init();auto caps=readcaps();auto start=chrono::steady_clock::now();
    for(int i: {0,1,2,3,4,5,6,7,8,35,58,59,110,591,595,1247,6950,6968}){
        V s=Gen().run(caps[i]);int nod=0,low=0;
        for(int k:s){
            bool h=false,d=false;
            for(int j=0;j<5;j++){int t=k%P;k/=P;h|=(aa[t]>=2||bb[t]>=2);d|=(aa[t]==3||bb[t]==3);}
            nod+=!d;low+=!h;
        }
        V cnt;
        for(int j=0;j<5;j++)for(int k=0;k<j;k++)cnt.push_back(step(s,k,j).size());
        cout<<"cap "<<i<<" n "<<caps[i].n<<" signatures "<<s.size()<<" no-D "<<nod<<" all-low "<<low
            <<" child range "<<*min_element(cnt.begin(),cnt.end())<<" "<<*max_element(cnt.begin(),cnt.end())<<"\n";
    }
    // A letter at the pentagon makes another member of the order-seven census.
    auto L=step(Gen().run(caps[0]),0,1);
    int isos=0;
    for(int i=1;i<=6;i++){
        auto s=Gen().run(caps[i]);if(s.size()!=L.size())continue;
        for(auto &p:perms){V y;for(int z:s)y.push_back(permstate(z,p));sort(y.begin(),y.end());isos+=(y==L);}
    }
    cout<<"Pentagon + adjacent letter matches census under "<<isos<<" port bijections\n";
    assert(isos>0);
    cout<<"seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
''')
subprocess.run(["g++","-O3","-std=c++17","trial.cpp","-o","trial"],check=True)
subprocess.run(["./trial"],check=True)
```
