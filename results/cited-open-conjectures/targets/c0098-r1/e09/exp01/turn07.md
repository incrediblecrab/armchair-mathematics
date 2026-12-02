```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

cpp = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using T=array<int,3>;
using M=array<U,3>;
using H=vector<int>;
using HS=array<H,3>;
int pc(U x){return __builtin_popcountll(x);}
int pos(U x){return __builtin_ctzll(x);}
U bit(int x){return U(1)<<x;}
constexpr U ALL=(U(1)<<36)-1,EXT=(U(1)<<35)-1;
U rot(U x,int n){return ((x<<n)|(x>>(36-n)))&ALL;}
U neg(U x){U z=0;for(;x;x&=x-1)z|=bit((36-pos(x))%36);return z;}
int I[]={0,0,1},J[]={1,2,2},Q[]={1,2,3,4,6,9,12,18,36},X[3][36],K[37][37];
U coset[9][36],extcos[3][9][36],tab[3][5][128],C[37][37];
void init(){
    C[0][0]=1;for(int n=1;n<=36;n++)for(int s=0;s<=n;s++)
        C[n][s]=C[n-1][s]+(s?C[n-1][s-1]:0);
    int power[36],inv[37],v[3][2]={{1,0},{0,1},{-1,-1}};
    power[0]=1;for(int e=1;e<36;e++)power[e]=2*power[e-1]%37;
    for(int a=1;a<37;a++)for(int b=1;b<37;b++)if(a*b%37==1)inv[a]=b;
    for(int t=0;t<3;t++)for(int e=0;e<36;e++){
        int i=I[t],j=J[t],x=(74+v[j][0]*power[e]-v[i][0])%37,y=(74+v[j][1]*power[e]-v[i][1])%37;
        int s=x?inv[x]*y%37:37;
        int z=X[t][e]=(s>=2&&s<=36?s-2:-1);
        if((z<0)!=(e==18))abort();
        for(int u=0;u<9;u++){
            int residue=e%(36/Q[u]);coset[u][residue]|=bit(e);
            if(z>=0)extcos[t][u][residue]|=bit(z);
        }
        if(z>=0)for(int m=0;m<128;m++)if(m&(1<<(z%7)))tab[t][z/7][m]|=bit(e);
    }
    for(int x=1;x<=36;x++)for(int y=1;y<=36;y++){
        K[x][y]=36;for(int q:Q)K[x][y]=min(K[x][y],q*((x+q-1)/q+(y+q-1)/q-1));
    }
}
struct Row{int k,E;T d;HS h;};
vector<Row> rows;
vector<H> shapes[37];
void gen(int k,int n,int hi,H&h){
    if(n)shapes[n].push_back(h);
    if(int(h.size())==k)return;
    for(int x=1;x<=min(37-k-n,hi);x++){h.push_back(x);gen(k,n+x,x,h);h.pop_back();}
}
using Levels=array<int,16>;
Levels original(int k,T d,const HS&h){
    Levels lb{};
    for(int t=0;t<3;t++){
        int i=I[t],j=J[t],l=3-i-j;
        Levels z{};
        for(int s=0;s<int(h[i].size());s++)for(int a=0;a<int(h[j].size());a++)
            z[s+a]=max(z[s+a],K[h[i][s]][h[j][a]]);
        for(int m=2*k-2;m>=0;m--){
            z[m]=max(z[m],z[m+1]);lb[m]=max(lb[m],z[m]-(d[l]>=m+1));
        }
    }
    return lb;
}
void inputs(){
    for(int k=3;k<=8;k++){
        H h;for(auto&v:shapes)v.clear();gen(k,0,37,h);
        for(int a=k;3*a<=36;a++)for(int b=a;a+2*b<=36;b++)for(int c=b;a+b+c<=36;c++){
            T d{a,b,c},cap;int E=36-a-b-c;
            for(int i=0;i<3;i++){
                cap[i]=min(E+min(k,d[i]-k+1),36-d[i]-max(d[(i+1)%3],d[(i+2)%3]));
                if(d[i]==k)cap[i]=min(cap[i],gcd(k-1,36));
            }
            for(int x=1;x<=cap[0];x++)for(int y=1;y<=cap[1];y++){
                T n{x,y,37-k-x-y};
                if(n[2]<1||n[2]>cap[2])continue;
                bool ok=true;
                for(int t=0;t<3;t++){
                    int i=I[t],j=J[t];
                    if((d[i]==d[j]&&n[i]>n[j])||n[i]+n[j]-k>36-d[i]-d[j])ok=false;
                }
                if(!ok)continue;
                vector<H> v[3];
                for(int i=0;i<3;i++)for(auto&h:shapes[n[i]])
                    if(int(h.size())<=d[i]-k+1 && n[i]-int(h.size())<=E)v[i].push_back(h);
                for(auto&A:v[0])for(auto&B:v[1])for(auto&D:v[2]){
                    HS h{A,B,D};
                    if((a==b&&x==y&&A>B)||(b==c&&y==n[2]&&B>D))continue;
                    auto lb=original(k,d,h);
                    if(accumulate(lb.begin(),lb.end(),0)<=E)rows.push_back({k,E,d,h});
                }
            }
        }
    }
}

// For sizes n and three active edges (or a two-edge star centered at 0),
// enumerate a SMALL covering family of allowed external slope masks.
// At each fixed point every surviving ratio can extend to n_l triangles.
int B,edges,need[3][9];T n;U masks=0;bool live;
U permitted(U f,int t){
    U r=0;int sz=pc(f);
    for(int u=0;u<9;u++){
        int q=Q[u],ng=need[t][u];if(q*ng>sz)continue;
        if(!u)return f;
        U z=0;
        for(int s=0;s<36/q;s++)if((f&coset[u][s])==coset[u][s])z|=coset[u][s];
        if(pc(z)>=q*ng)r|=z;
    }
    return r;
}
void masktest(U m){
    masks++;M f{};
    for(int t=0;t<3;t++){
        if(t>=edges){f[t]=ALL;continue;}
        f[t]=bit(18);for(int s=0;s<5;s++)f[t]|=tab[t][s][(m>>(s*7))&127];
    }
    for(;;){
        M old=f;
        for(int t=0;t<3;t++)if(!(f[t]=permitted(f[t],t)))return;
        U inv=neg(f[2]);
        for(int t=0;t<3;t++){
            U z=0;
            for(U x=f[t];x;x&=x-1){
                int e=pos(x);
                U w=t==0?(f[1]&rot(f[2],e)):t==1?(f[0]&rot(inv,e)):(f[1]&rot(f[0],e));
                if(pc(w)>=n[3-I[t]-J[t]])z|=bit(e);
            }
            if(!(f[t]=z))return;
        }
        if(old==f){live=true;return;}
    }
}
void extras(U base,U free,int left){
    if(live)return;
    if(!left){masktest(base);return;}
    if(pc(free)==left){masktest(base|free);return;}
    while(pc(free)>=left&&!live){
        U b=free&-free;free^=b;extras(base|b,free,left-1);
    }
}
void seeds(int t,int u,int j,int need,U m){
    if(live)return;
    if(!need){if(pc(m)<=B)extras(m,EXT^m,B-pc(m));return;}
    for(int s=j;s+need<=36/Q[u]&&!live;s++)seeds(t,u,s+1,need-1,m|extcos[t][u][s]);
}
map<array<int,4>,int> cacheLB;
U cheap=0,expensive=0;
int jointLB(T ns,int edge){
    if(edge==3)sort(ns.begin(),ns.end());
    else if(ns[1]>ns[2])swap(ns[1],ns[2]);
    array<int,4> key={ns[0],ns[1],ns[2],edge};
    auto it=cacheLB.find(key);if(it!=cacheLB.end())return it->second;
    n=ns;edges=edge;
    int lower=0;
    for(int t=0;t<3;t++){
        int x=n[I[t]],y=n[J[t]];
        for(int u=0;u<9;u++){int q=Q[u];need[t][u]=(x+q-1)/q+(y+q-1)/q-1;}
        if(t<edges)lower=max(lower,K[x][y]-1);
    }
    for(B=lower;B<=27;B++){
        U best=~U(0);int seed=0;
        for(int t=0;t<edges;t++){
            U work=0;
            for(int u=0;u<9;u++){
                int q=Q[u],cnt=need[t][u],g=36/q,m=q*cnt;
                if(m>B+1)continue;
                work+=C[g-1][cnt-1]*C[36-m][B+1-m];
                if(m<=B)work+=C[g-1][cnt]*C[35-m][B-m];
            }
            if(work<best){best=work;seed=t;}
        }
        if(best>25000){expensive++;break;}
        live=false;
        for(int u=0;u<9&&!live;u++)if(Q[u]*need[seed][u]<=B+1)
            seeds(seed,u,0,need[seed][u],0);
        cheap++;
        if(live)break;
    }
    return cacheLB[key]=B;
}

// Test nested height sets explicitly: first h_i(s) entries in a
// multiplicative subgroup cycle, with independent translates on rays 1,2.
struct Curve{array<U,16> layer{};int internal=0;};
using Curves=array<Curve,36>;
map<pair<int,pair<H,H>>,Curves> lookup;
const Curves& pattern(int t,const H&a,const H&b){
    auto key=make_pair(t,make_pair(a,b));
    auto ins=lookup.try_emplace(key);auto&v=ins.first->second;
    if(!ins.second)return v;
    int sa=36/(*lower_bound(Q,Q+9,a[0])),sb=36/(*lower_bound(Q,Q+9,b[0]));
    for(int i=0;i<a[0];i++)for(int j=0;j<b[0];j++){
        int w=count_if(a.begin(),a.end(),[&](int n){return n>i;})+
              count_if(b.begin(),b.end(),[&](int n){return n>j;})-1;
        for(int s=0;s<36;s++){
            int e=(108+j*sb-i*sa+s)%36,z=X[t][e];
            if(z<0)v[s].internal=max(v[s].internal,w);
            else for(int m=0;m<w;m++)v[s].layer[m]|=bit(z);
        }
    }
    return v;
}
int main(){
    init();inputs();int nr[9]={},un[9]={},yes[9]={},printed[9]={};
    set<T> budgets[9],budyes[9];map<int,int> caphist[9];
    const Curves* pat[3];auto start=chrono::steady_clock::now();
    for(const auto& row:rows){
        int k=row.k,E=row.E;auto d=row.d;const auto&h=row.h;nr[k]++;
        auto lb=original(k,d,h);
        for(int a=0;a<int(h[0].size());a++)for(int b=0;b<int(h[1].size());b++)
        for(int c=0;c<int(h[2].size());c++){
            T s{a,b,c},size{h[0][a],h[1][b],h[2][c]};
            T levels{a+b,a+c,b+c};
            int m=*min_element(levels.begin(),levels.end());
            lb[m]=max(lb[m],jointLB(size,3));
            for(int i=0;i<3;i++){
                int j=(i+1)%3,l=(i+2)%3,lev=s[i]+min(s[j],s[l]);
                if(lev>m)lb[lev]=max(lb[lev],jointLB({size[i],size[j],size[l]},2));
            }
        }
        for(int m=2*k-2;m>=0;m--)lb[m]=max(lb[m],lb[m+1]);
        int bound=accumulate(lb.begin(),lb.end(),0);
        if(bound>E)continue;
        un[k]++;budgets[k].insert(d);caphist[k][E-bound]++;
        for(int t=0;t<3;t++)pat[t]=&pattern(t,h[I[t]],h[J[t]]);
        bool pass=false;
        for(int u=0;u<36&&!pass;u++)for(int v=0;v<36&&!pass;v++){
            const Curve&A=(*pat[0])[u],&B=(*pat[1])[v],&C=(*pat[2])[(36+v-u)%36];
            if(A.internal>d[2]||B.internal>d[1]||C.internal>d[0])continue;
            int w=0;
            for(int m=0;m<2*k-1&&w<=E;m++)w+=pc(A.layer[m]|B.layer[m]|C.layer[m]);
            if(w<=E){
                yes[k]++;budyes[k].insert(d);pass=true;
                if(printed[k]++<2){
                    cout<<"FULL HEIGHT WITNESS k="<<k<<" d="<<d[0]<<","<<d[1]<<","<<d[2]<<" E="<<E;
                    cout<<" h=";for(auto&t:h){cout<<"(";for(int x:t)cout<<x<<",";cout<<")";}
                    cout<<" shifts=0,"<<u<<","<<v<<" cost="<<w<<" layers=";
                    for(int m=0;m<2*k-1;m++)cout<<pc(A.layer[m]|B.layer[m]|C.layer[m])<<",";
                    cout<<endl;
                }
            }
        }
    }
    for(int k=3;k<=8;k++){
        cout<<"k="<<k<<" before="<<nr[k]<<" surviving_refined_lower_bound="<<un[k]
            <<" budgets="<<budgets[k].size()<<" constructive_weighted_passes="<<yes[k]
            <<" budgets="<<budyes[k].size()<<" slack_histogram=";
        for(auto[a,b]:caphist[k])cout<<a<<":"<<b<<",";
        cout<<endl;
    }
    cout<<"distinct threshold triples="<<cacheLB.size()<<" mask visits="<<masks
        <<" completed small searches="<<cheap<<" stopped_at_large_cover="<<expensive
        <<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
'''
with TemporaryDirectory() as tmp:
    src=Path(tmp)/"weighted.cpp"; exe=Path(tmp)/"weighted"
    src.write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","-mpopcnt",str(src),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],check=True)
```
