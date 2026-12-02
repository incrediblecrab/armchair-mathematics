```python
from pathlib import Path
import tempfile, subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <climits>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using ll=long long;
using big=__int128;
using Poly=array<ll,8>;
using Gamma=array<ll,4>;
struct G {
    int n;
    int a[12][12]{};
    void add(int u,int v,int k){a[u][v]+=k;if(u!=v)a[v][u]+=k;}
};
struct Part {int o[12]{},e[12]{},k=0;};
string canon(const G& g,Part p){
    int n=g.n;
    while(p.k<n){
        array<unsigned char,13> s[12]{};
        for(int v=0;v<n;v++){
            s[v][0]=g.a[v][v];
            for(int t=0,j=0;t<p.k;t++)for(;j<p.e[t];j++)s[v][1+t]+=g.a[v][p.o[j]];
        }
        Part q=p;q.k=0;
        for(int t=0,l=0;t<p.k;t++){
            int h=p.e[t];sort(q.o+l,q.o+h,[&](int u,int v){return s[u]<s[v];});
            for(int j=l+1;j<h;j++)if(s[q.o[j-1]]!=s[q.o[j]])q.e[q.k++]=j;
            q.e[q.k++]=h;l=h;
        }
        bool stable=q.k==p.k;p=q;if(stable)break;
    }
    if(p.k==n){
        string s;for(int i=0;i<n;i++)for(int j=i;j<n;j++)s+=char(g.a[p.o[i]][p.o[j]]);
        return s;
    }
    int t=-1,l=0,z=n+1;
    for(int i=0,b=0;i<p.k;i++){int d=p.e[i]-b;if(d>1&&d<z)t=i,l=b,z=d;b=p.e[i];}
    string best;
    for(int j=l;j<l+z;j++){
        int u=p.o[j];bool skip=false;
        for(int h=l;h<j&&!skip;h++){
            int v=p.o[h];bool twin=g.a[u][u]==g.a[v][v];
            for(int k=0;k<n&&twin;k++)if(k!=u&&k!=v)twin=g.a[u][k]==g.a[v][k];
            skip=twin;
        }
        if(skip)continue;
        Part q=p;swap(q.o[l],q.o[j]);
        for(int h=q.k;h>t;h--)q.e[h]=q.e[h-1];
        q.e[t]=l+1;q.k++;
        string s=canon(g,q);if(best.empty()||s<best)best=s;
    }
    return best;
}
string key(const G& g){Part p;p.k=1;p.e[0]=g.n;for(int i=0;i<g.n;i++)p.o[i]=i;return canon(g,p);}
G unpack(int n,const string& s){
    G g{n};int k=0;for(int i=0;i<n;i++)for(int j=i;j<n;j++)g.add(i,j,s[k++]);return g;
}
void splits(const G& g,unordered_set<string>& dest){
    int n=g.n;
    for(int u=0;u<n;u++){
        int loops=g.a[u][u],deg=2*loops;
        vector<int> nb;
        for(int v=0;v<n;v++)if(v!=u&&g.a[u][v])nb.push_back(v),deg+=g.a[u][v];
        if(deg<4)continue;
        array<int,12> cc;cc.fill(-1);int num=0;cc[u]=-2;
        for(int v=0;v<n;v++)if(cc[v]==-1){
            int st[12],k=0;cc[v]=num;st[k++]=v;
            while(k){int x=st[--k];for(int y=0;y<n;y++)if(cc[y]==-1&&g.a[x][y])cc[y]=num,st[k++]=y;}
            num++;
        }
        G h=g;h.n++;
        auto sub=[&](auto&& self,int i,int moved,int left,int right,int cross)->void{
            if(2*moved>deg)return;
            if(i==(int)nb.size()){
                if(moved>=2&&(cross||(left&right)))dest.insert(key(h));
                return;
            }
            int v=nb[i],k=g.a[u][v],bit=1<<cc[v];
            for(int j=0;j<=k;j++){
                h.a[n][v]=h.a[v][n]=j;h.a[u][v]=h.a[v][u]=k-j;
                self(self,i+1,moved+j,left|(j<k?bit:0),right|(j?bit:0),cross);
            }
        };
        for(int b=0;b<=loops;b++)for(int c=0;c<=loops-b;c++){
            h.a[u][u]=loops-b-c;h.a[n][n]=b;h.a[u][n]=h.a[n][u]=1+c;
            sub(sub,0,2*b+c,0,0,c);
        }
    }
}
vector<pair<int,int>> edges(const G& g){
    vector<pair<int,int>> E;
    for(int u=0;u<g.n;u++)for(int v=u;v<g.n;v++)for(int i=0;i<g.a[u][v];i++)E.push_back({u,v});
    return E;
}
string dec(big q){
    if(q<0)return "-"+dec(-q);
    if(q<10)return string(1,char('0'+q));
    return dec(q/10)+char('0'+q%10);
}
ll ng=0,nflat=0,nint=0,ndrop=0,nsep=0,masktotal=0;
big dmin=-1,dmax=-1;
Gamma minima={LLONG_MAX,LLONG_MAX,LLONG_MAX,LLONG_MAX},glo{},ghi{};
vector<pair<int,int>> elo,ehi;
set<Gamma> distinctg;
struct Layer{vector<int> b;vector<Poly> h;};
void test(const G& g){
    auto E=edges(g);int m=E.size(),N=1<<m;
    assert(m==g.n+6);
    int piv[12]{},wit[12]{};
    vector<int> even={0};
    for(int i=0;i<m;i++){
        auto [u,v]=E[i];int c=(1<<u)^(1<<v),b=1<<i;
        while(c){
            int j=31-__builtin_clz(c);
            if(!piv[j]){piv[j]=c;wit[j]=b;break;}
            c^=piv[j];b^=wit[j];
        }
        if(!c){
            int sz=even.size();
            for(int j=0;j<sz;j++)even.push_back(even[j]^b);
        }
    }
    assert(even.size()==128);
    // Count even subgraphs supported on each B, in the ORIGINAL edge set.
    vector<uint8_t> cnt(N);
    for(int b:even)cnt[b]=1;
    for(int d=1;d<N;d*=2)for(int b=0;b<N;b+=2*d)
        for(int j=b;j<b+d;j++)cnt[j+d]+=cnt[j];
    Layer L[8];
    ll forests=0;
    for(int b=0;b<N;b++){
        int p=cnt[b];assert(p&&!(p&(p-1)));
        if(p==1)forests+=__builtin_parity(b)?-1:1;
        int j=b;
        for(;j;j&=j-1)if(cnt[b^(j&-j)]==p)break;
        if(!j)L[__builtin_ctz(p)].b.push_back(b);
    }
    assert(L[0].b==vector<int>{0}&&L[7].b==vector<int>{N-1});
    L[0].h.push_back(Poly{1});
    for(int k=1;k<=7;k++){
        L[k].h.reserve(L[k].b.size());
        for(int B:L[k].b){
            Poly h{};h[k]=(k%2?-1:1);
            for(int a=0;a<k;a++){
                Poly sum{};int w=max(1,a),hits=0;
                for(size_t i=0;i<L[a].b.size();i++)if(!(L[a].b[i]&~B)){
                    for(int j=0;j<w;j++)sum[j]+=L[a].h[i][j];
                    hits++;
                }
                nint+=hits;
                int gap=k-a,sg=gap%2?1:-1;
                for(int j=0;j<w;j++)for(int i=0;i<=gap;i++)h[i+j]+=sg*sum[j];
            }
            assert(h[k]==0);
            for(int j=0;j<k;j++)assert(h[j]>0&&h[j]==h[k-1-j]);
            L[k].h.push_back(h);
        }
    }
    for(auto& l:L)nflat+=l.b.size();
    ng++;masktotal+=N;
    auto h=L[7].h[0];
    assert(h[0]==(((7+m)%2)?-forests:forests));
    ll a=h[0],b=h[1]-6*a,c=h[2]-15*a-4*b,d=h[3]-20*a-6*b-2*c;
    Gamma gam={a,b,c,d};distinctg.insert(gam);
    Gamma vals={a,-1000*a+100*b-10*c+d,a-b+c-d,d};
    for(int j=0;j<4;j++)minima[j]=min(minima[j],vals[j]);
    if(d==0)ndrop++;
    if(*min_element(vals.begin(),vals.end())<=0){
        nsep++;
        cout<<"separator exception Gamma";for(auto x:gam)cout<<" "<<x;
        cout<<" edges";for(auto [u,v]:E)cout<<" "<<u<<","<<v;cout<<endl;
    }
    big A=a,B=b,C=c,D=d;
    big disc=B*B*C*C-4*D*B*B*B-4*C*C*C*A-27*D*D*A*A+18*A*B*C*D;
    if(dmin==-1||disc<dmin)dmin=disc,glo=gam,elo=E;
    if(dmax==-1||disc>dmax)dmax=disc,ghi=gam,ehi=E;
}
int main(){
    unordered_set<string> layer{string(1,char(7))};
    const int expected[]={0,1,15,122,689,2561,6620,11575,14073,11411,6173,1928,365};
    auto start=chrono::steady_clock::now();
    for(int n=1;n<=12;n++){
        assert(int(layer.size())==expected[n]);
        unordered_set<string> next;
        for(auto& s:layer){
            auto g=unpack(n,s);
            test(g);
            if(n<12)splits(g,next);
        }
        cout<<"n "<<n<<" tested "<<layer.size()<<" cumulative "<<ng<<" distinct gamma "<<distinctg.size()
            <<" flats "<<nflat<<" strict nested pairs "<<nint<<" seconds "
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        layer.swap(next);
    }
    cout<<"edge masks "<<masktotal<<" core classes "<<ng<<" exact separator minima";
    for(auto x:minima)cout<<" "<<x;
    cout<<" exceptions "<<nsep<<" degree drops "<<ndrop<<endl;
    for(int z=0;z<2;z++){
        cout<<(z?"maximum":"minimum")<<" discriminant "<<dec(z?dmax:dmin)<<" Gamma";
        for(auto x:(z?ghi:glo))cout<<" "<<x;
        cout<<" edges";for(auto [u,v]:(z?ehi:elo))cout<<" "<<u<<","<<v;
        cout<<endl;
    }
}
'''
with tempfile.TemporaryDirectory(prefix="cographic-direct-") as t:
    w=Path(t)
    (w/"direct.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","-march=native","direct.cpp","-o","direct"],cwd=w,check=True)
    subprocess.run([str(w/"direct")],cwd=w,check=True)
```
