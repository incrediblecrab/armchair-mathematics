```python
from pathlib import Path
import tempfile, subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned;
using LL=long long;
constexpr int L=16;
int pc(U x){return __builtin_popcount(x);}
int ix(U x){assert(x);return __builtin_ctz(x);}
struct Map {
    int n=0,d[L]{};
    signed char r[2][L][L];
    Map(){memset(r,-1,sizeof r);}
    void face(int a,int b,int c,bool add){
        for(int i=0;i<3;i++){
            if(add){
                assert(r[0][a][b]<0 && r[1][a][c]<0);
                r[0][a][b]=c;r[1][a][c]=b;++d[a];
            }else{
                assert(r[0][a][b]==c && r[1][a][c]==b);
                r[0][a][b]=r[1][a][c]=-1;--d[a];
            }
            int q=a;a=b;b=c;c=q;
        }
    }
};
Map decode(int n,const string &s){
    Map g;g.n=n;int p=0;
    for(int u=0;u<n;u++){
        int d=g.d[u]=s[p++];
        for(int i=0;i<d;i++){
            int b=s[p+i],c=s[p+(i+1)%d];g.r[0][u][b]=c;g.r[1][u][c]=b;
        }
        p+=d;
    }
    assert(p==int(s.size()));return g;
}
int root(int *p,int u){while(p[u]!=u)u=p[u];return u;}
string canon(const Map &g,U *orbit=nullptr){
    int md=*min_element(g.d,g.d+g.n),base[L]{},par[L]{};
    U bestSig=~0u;string best;
    for(int u=0;u<g.n;u++)if(g.d[u]==md)
    for(int v=0;v<g.n;v++)if(g.r[0][u][v]>=0)
    for(int dir=0;dir<2;dir++){
        auto &r=g.r[dir];U sig=0;
        for(int w=v,k=0;k<md;k++,w=r[u][w])sig=16*sig+g.d[w];
        if(sig>bestSig)continue;
        if(sig<bestSig){best.clear();bestSig=sig;}
        int id[L],seq[L],start[L],len=1;
        fill(id,id+g.n,-1);seq[0]=u;id[u]=0;start[u]=v;
        string s;s.reserve(7*g.n-12);
        for(int i=0;i<len;i++){
            int a=seq[i],b=start[a];s.push_back(g.d[a]);
            do{
                if(id[b]<0){id[b]=len;seq[len++]=b;start[b]=a;}
                s.push_back(id[b]);b=r[a][b];
            }while(b!=start[a]);
        }
        assert(len==g.n);
        if(best.empty() || s<best){
            best=s;if(orbit){copy(seq,seq+len,base);iota(par,par+len,0);}
        }else if(orbit && s==best){
            for(int i=0;i<len;i++){int a=root(par,base[i]),b=root(par,seq[i]);par[b]=a;}
        }
    }
    if(orbit){
        U seen=0;*orbit=0;
        for(int i=0;i<g.n;i++){
            U b=1u<<root(par,i);if(!(seen&b)){seen|=b;*orbit|=1u<<i;}
        }
    }
    return best;
}
void children(const Map &g,unordered_set<string>&out){
    for(int u=0;u<g.n;u++)
    for(int a=0;a<g.n;a++)if(g.r[0][u][a]>=0){
        int x[4]={a};for(int j=1;j<4;j++)x[j]=g.r[0][u][x[j-1]];
        for(int d=3;d<=5 && d-1<=g.d[u];d++){
            if(d==3 && (u>a || u>x[1]))continue;
            bool ok=true;
            for(int i=0;i<g.n;i++)
                if(g.d[i]+(i==u)*(4-d)+(i==a || i==x[d-2])<d){ok=false;break;}
            if(!ok)continue;
            Map h=g;int z=h.n++;
            for(int j=0;j<d-2;j++)h.face(u,x[j],x[j+1],false);
            for(int j=0;j<d-2;j++)h.face(z,x[j],x[j+1],true);
            h.face(u,a,z,true);h.face(u,z,x[d-2],true);
            out.insert(canon(h));
        }
    }
}
LL ch[32][32];
struct Stats{
    LL disks=0,masks=0,states=0,charts=0,rootzero=0,nonproper=0;
    int peak=0,si=-1,hi=-1;
}st;
struct Chart{U rainbow,def; array<U,4> col;};
struct Disk{
    int n,f=0,kmin,local=0;
    U adj[L]{},inc[L]{},tri[32]{},full,all;
    vector<U> done;
    vector<Chart> charts;
    Disk(const Map &g,int h):n(g.n-1),kmin(16-n){
        int id[L],p=0;for(int a=0;a<g.n;a++)if(a!=h)id[a]=p++;
        for(int a=0;a<g.n;a++)if(a!=h)
        for(int b=0;b<g.n;b++)if(b!=h && g.r[0][a][b]>=0){
            adj[id[a]]|=1u<<id[b];int c=g.r[0][a][b];
            if(c!=h && a<b && a<c){
                U t=tri[f]=(1u<<id[a])|(1u<<id[b])|(1u<<id[c]);
                for(;t;t&=t-1)inc[ix(t)]|=1u<<f;
                ++f;
            }
        }
        assert(f==2*g.n-4-g.d[h]);full=(1u<<f)-1;all=(1u<<n)-1;
    }
    int seen(U a,const array<U,4>&c)const{
        return bool(a&c[0])+bool(a&c[1])+bool(a&c[2])+bool(a&c[3]);
    }
    U deficient(const array<U,4>&c)const{
        U d=0;for(int v=0;v<n;v++)if(seen(adj[v],c)<min(3,pc(adj[v])))d|=1u<<v;
        return d;
    }
    struct Search{
        const Disk&g;U must,edge[L]{},fin[L]{},pen[L]{},bestD=0;
        array<U,4> col{},ans{};int order[L],best=100,trials=0,limit;
        Search(const Disk&g,U B,U must,int lim):g(g),must(must),limit(lim){
            auto clique=[&](U a){for(U z=a;z;z&=z-1)edge[ix(z)]|=a^(z&-z);};
            for(U z=B;z;z&=z-1)clique(g.tri[ix(z)]);
            for(U z=must;z;z&=z-1){U a=g.adj[ix(z)];if(pc(a)<=3)clique(a);}
            U used=0;
            for(int i=0;i<g.n;i++){
                int score=-1,v=-1;
                for(U z=g.all^used;z;z&=z-1){
                    int w=ix(z),s=32*pc(edge[w]&used)+pc(edge[w]);
                    if(s>score){score=s;v=w;}
                }
                order[i]=v;used|=1u<<v;
                for(U z=must;z;z&=z-1){
                    int w=ix(z);U a=g.adj[w];
                    if(pc(a)>3 && (a&(1u<<v))){
                        int left=pc(a&~used);
                        if(left==0)fin[i]|=1u<<w;
                        if(left==1)pen[i]|=1u<<w;
                    }
                }
            }
        }
        bool rec(int i,int colors){
            if(i==g.n){
                U d=g.deficient(col);assert(!(d&must));++trials;
                if(pc(d)<best){best=pc(d);bestD=d;ans=col;}
                return best<=1 || trials>=limit;
            }
            int v=order[i];U b=1u<<v;
            for(int c=0;c<min(4,colors+1);c++)if(!(col[c]&edge[v])){
                col[c]|=b;bool ok=true;
                for(U z=fin[i]|pen[i];z;z&=z-1){
                    int w=ix(z);if(g.seen(g.adj[w],col)<2+int((fin[i]>>w)&1)){ok=false;break;}
                }
                if(ok && rec(i+1,max(colors,c+1)))return true;
                col[c]^=b;
            }
            return false;
        }
        bool solve(){rec(0,0);return best!=100;}
    };
    void verify(U B,const Chart &w)const{
        int color[48],deg[48]{},neighborColors[48]{},p=n;
        fill(color,color+48,-1);
        for(int c=0;c<4;c++)for(U z=w.col[c];z;z&=z-1){
            int v=ix(z);assert(v<n && color[v]<0);color[v]=c;
        }
        for(int v=0;v<n;v++){
            assert(color[v]>=0);
            for(U z=adj[v];z;z&=z-1){neighborColors[v]|=1<<color[ix(z)];++deg[v];}
            assert(bool(w.def&(1u<<v))==(pc(neighborColors[v])<min(3,deg[v])));
        }
        for(int j=0;j<f;j++){
            U m=0;for(U z=tri[j];z;z&=z-1)m|=1u<<color[ix(z)];
            assert((pc(m)==3)==bool(w.rainbow&(1u<<j)));
            if(B&(1u<<j)){
                assert(pc(m)==3);color[p]=ix(15^m);deg[p]=3;neighborColors[p]=m;
                for(U z=tri[j];z;z&=z-1){int v=ix(z);++deg[v];neighborColors[v]|=1<<color[p];}
                ++p;
            }
        }
        for(int v=0;v<p;v++)assert(pc(neighborColors[v])>=min(3,deg[v]));
    }
    void close(U B){
        for(U p:done)if(!(B&~p))return;
        done.erase(remove_if(done.begin(),done.end(),[&](U p){return !(p&~B);}),done.end());
        done.push_back(B);
    }
    bool cover(U B){
        if(pc(B)<kmin)return true;
        for(U p:done)if(!(B&~p))return true;
        ++st.states;++local;
        U must=0;for(int v=0;v<n;v++)if(!(inc[v]&B))must|=1u<<v;
        Chart w{};bool found=false;
        for(const auto &q:charts)if(!(B&~q.rainbow) && !(must&q.def)){
            w=q;found=true;break;
        }
        if(!found){
            Search strong(*this,B,all,1);
            if(strong.solve()){
                w.col=strong.ans;assert(strong.bestD==0);if(B==full)++st.rootzero;
            }else{
                Search exact(*this,B,must,24);
                if(!exact.solve()){
                    cout<<"CANDIDATE base="<<n<<" selected="<<B<<endl;
                    vector<vector<int>> a(n+pc(B));
                    for(int i=0;i<n;i++)for(U z=adj[i];z;z&=z-1)a[i].push_back(ix(z));
                    int p=n;for(U t=B;t;t&=t-1,++p)for(U z=tri[ix(t)];z;z&=z-1){
                        a[p].push_back(ix(z));a[ix(z)].push_back(p);
                    }
                    for(int i=0;i<(int)a.size();i++){cout<<i<<":";for(int j:a[i])cout<<" "<<j;cout<<endl;}
                    return false;
                }
                w.col=exact.ans;w.def=exact.bestD;assert(w.def);
            }
            for(int j=0;j<f;j++)if(seen(tri[j],w.col)==3)w.rainbow|=1u<<j;
            ++st.charts;st.nonproper+=(w.rainbow!=full);
            if(w.def)charts.push_back(w);
        }
        verify(B,w);
        if(!w.def){close(w.rainbow);return true;}
        vector<U> sub;
        for(U z=w.def;z;z&=z-1){
            U q=B&~inc[ix(z)];assert(q!=B);
            if(pc(q)>=kmin)sub.push_back(q);
        }
        sort(sub.begin(),sub.end(),[](U a,U b){return pc(a)>pc(b);});
        for(U q:sub)if(!cover(q))return false;
        close(B);return true;
    }
};
int main(){
    Map t;t.n=4;t.face(0,1,2,true);t.face(0,3,1,true);
    t.face(0,2,3,true);t.face(1,3,2,true);
    vector<string> level={canon(t)};
    for(int i=0;i<32;i++){
        ch[i][0]=ch[i][i]=1;for(int j=1;j<i;j++)ch[i][j]=ch[i-1][j-1]+ch[i-1][j];
    }
    int known[]={1,1,2,5,14,50,233,1249,7595,49566};
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    cout<<"status base sphere_end eligible_disks masks states charts root_zero nonproper_charts peak peak_sphere peak_hole seconds"<<endl;
    for(int n=4;n<=13;n++){
        assert(level.size()==size_t(known[n-4]));unordered_set<string> next;st={};
        for(int i=0;i<(int)level.size();i++){
            Map g=decode(n,level[i]);
            if(n>=8){
                U orbits=0;string s=canon(g,&orbits);assert(s==level[i]);
                for(U z=orbits;z;z&=z-1){
                    int h=ix(z);Disk d(g,h);if(d.f<d.kmin)continue;
                    ++st.disks;for(int k=d.kmin;k<=d.f;k++)st.masks+=ch[d.f][k];
                    if(!d.cover(d.full))return 3;
                    if(d.local>st.peak){st.peak=d.local;st.si=i;st.hi=h;}
                }
            }
            if(n<13)children(g,next);
            if(i+1==(int)level.size() || (n>=12 && (i+1)%2000==0)){
                cout<<(i+1==(int)level.size()?"PASS":"PREFIX")<<" "<<n-1<<" "<<i+1<<" "
                    <<st.disks<<" "<<st.masks<<" "<<st.states<<" "<<st.charts<<" "<<st.rootzero<<" "
                    <<st.nonproper<<" "<<st.peak<<" "<<st.si<<" "<<st.hi<<" "<<sec()<<endl;
            }
        }
        level.assign(next.begin(),next.end());sort(level.begin(),level.end());
    }
}
'''
with tempfile.TemporaryDirectory(prefix="faceguard_", dir=".") as name:
    work = Path(name).resolve()
    (work / "test.cpp").write_text(src)
    subprocess.run(["c++", "-std=c++17", "-O3", "-march=native", "test.cpp", "-o", "test"],
                   cwd=work, check=True)
    try:
        p = subprocess.run([str(work / "test")], cwd=work, timeout=282)
        print("returncode", p.returncode, flush=True)
    except subprocess.TimeoutExpired:
        print("Time limit; only completed prefixes above are certified.", flush=True)
```
