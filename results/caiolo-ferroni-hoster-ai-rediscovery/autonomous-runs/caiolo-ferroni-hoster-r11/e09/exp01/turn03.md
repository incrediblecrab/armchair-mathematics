```python
import subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using ll=long long;
using V=array<ll,4>;
struct G {
    int n;
    int a[12][12]{};
    void add(int i,int j,int q=1){a[i][j]+=q;if(i!=j)a[j][i]+=q;}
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
// Inverse nonloop contraction. Old bridges cannot be created except for
// the newly inserted edge, which must be tested separately.
void splits(const G& g,unordered_set<string>& dest){
    int n=g.n;
    for(int u=0;u<n;u++){
        int loops=g.a[u][u],deg=2*loops;
        vector<int> nb;
        for(int v=0;v<n;v++)if(v!=u&&g.a[u][v])nb.push_back(v),deg+=g.a[u][v];
        if(deg<4)continue;
        int cc[12],num=0;fill(cc,cc+n,-1);cc[u]=-2;
        for(int v=0;v<n;v++)if(cc[v]==-1){
            int st[12],k=0;cc[v]=num;st[k++]=v;
            while(k){int x=st[--k];for(int y=0;y<n;y++)if(cc[y]==-1&&g.a[x][y])cc[y]=num,st[k++]=y;}
            num++;
        }
        G h=g;h.n++;
        auto sub=[&](auto&& self,int i,int moved,int left,int right,int cross)->void{
            if(2*moved>deg)return; // swapping the two new vertices covers the other half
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
vector<int> columns(const G& g){
    auto E=edges(g);int piv[12]{},wit[12]{};
    vector<int> col(E.size());int r=0;
    for(int i=0;i<(int)E.size();i++){
        auto [u,v]=E[i];int c=(1<<u)^(1<<v),b=1<<i;
        while(c){
            int j=31-__builtin_clz(c);
            if(!piv[j]){piv[j]=c;wit[j]=b;break;}
            c^=piv[j];b^=wit[j];
        }
        if(!c){
            for(int j=0;j<=i;j++)if(b>>j&1)col[j]|=1<<r;
            r++;
        }
    }
    assert(r==7);for(int c:col)assert(c);
    // Parallel cographic columns can be identified for EVERY restriction:
    // keep the column if the restriction contains any member of its class.
    sort(col.begin(),col.end());col.erase(unique(col.begin(),col.end()),col.end());return col;
}
set<V> pol;
V minima={LLONG_MAX,LLONG_MAX,LLONG_MAX,LLONG_MAX};
long long tested=0,badsep=0;
map<int,int> widths;
void screen(const G& g){
    auto col=columns(g);int m=col.size(),N=1<<m;
    widths[m]++;
    // Compute binary ranks for every restriction, via all linear functionals
    // vanishing on it: their number is 2^(7-rank).
    vector<int> ann(N);
    for(int v=0;v<128;v++){
        int s=0;for(int j=0;j<m;j++)if(!__builtin_parity(v&col[j]))s|=1<<j;
        ann[s]++;
    }
    for(int d=1;d<N;d*=2)for(int b=0;b<N;b+=2*d)for(int i=b;i<b+d;i++)ann[i]+=ann[i+d];
    vector<unsigned char> rk(N);
    for(int i=0;i<N;i++){assert(ann[i]&&!(ann[i]&(ann[i]-1)));rk[i]=7-__builtin_ctz(ann[i]);}
    assert(rk.back()==7);
    vector<V> v(N),z(N);
    v[0][0]=1;
    for(int a=0;a<7;a++){
        ll M=0;
        for(int s=0;s<N;s++){
            if(rk[s]==a){z[s]=v[s];for(ll q:z[s])M=max(M,llabs(q));}
            else z[s]={};
        }
        // Every intermediate subset transform is bounded by 3^m*M.
        // This also bounds each of at most 4*7 accumulated polynomial terms.
        ll power=1;for(int i=0;i<m;i++)power*=3;
        assert((__int128)power*M*32<LLONG_MAX);
        // Flat indicator for F in M|S:
        // sum_{F<=A<=S, rk(A)=rk(F)} (-1)^(|A|-|F|).
        // First do this restricted Boolean Mobius transform, then full zeta.
        for(int d=1;d<N;d*=2)for(int b=0;b<N;b+=2*d)for(int s=b;s<b+d;s++)
            if(rk[s]==a&&rk[s+d]==a)for(int j=0;j<4;j++)z[s+d][j]-=z[s][j];
        for(int d=1;d<N;d*=2)for(int b=0;b<N;b+=2*d)for(int s=b;s<b+d;s++)
            for(int j=0;j<4;j++)z[s+d][j]+=z[s][j];
        for(int s=0;s<N;s++)if(rk[s]>a){
            int k=rk[s],d=k-a,sg=d%2?1:-1;
            // Lower intervals compute v=K^{-1}; on rank 7 accumulate
            // H*=vB directly, so B_d-K_d replaces -K_d.
            int last=d-(k==7);
            for(int j=0;j<4;j++){
                ll q=0;for(int i=0;i<=min(j,last);i++)q+=z[s][j-i];
                v[s][j]+=sg*q;
            }
        }
    }
    for(int s=0;s<N;s++)if(rk[s]==7){
        auto [p,q,t,u]=v[s];
        ll a=p,b=q-6*a,c=t-15*a-4*b,d=u-20*a-6*b-2*c;
        V gam={a,b,c,d};
        V signs={a,-1000*a+100*b-10*c+d,a-b+c-d,d};
        for(int j=0;j<4;j++)minima[j]=min(minima[j],signs[j]);
        if(*min_element(signs.begin(),signs.end())<=0){
            if(!badsep){
                cout<<"FIRST separator exception Gamma";for(auto h:gam)cout<<" "<<h;
                cout<<" columns";for(int j=0;j<m;j++)if(s>>j&1)cout<<" "<<col[j];
                cout<<" parent edges";for(auto [i,j]:edges(g))cout<<" "<<i<<","<<j;
                cout<<endl;
            }
            badsep++;
        }
        tested++;pol.insert(gam);
    }
}
int main(){
    unordered_set<string> curr{string(1,char(7))};
    const auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    for(int n=1;n<=12;n++){
        unordered_set<string> next;int looped=0,simple=0;
        for(const auto& s:curr){
            G g=unpack(n,s);bool L=false,S=true;
            for(int i=0;i<n;i++){L|=!!g.a[i][i];for(int j=i;j<n;j++)if(g.a[i][j]>1)S=false;}
            looped+=L;simple+=S&&!L;
            if(n<12)splits(g,next);
        }
        cout<<"n "<<n<<" classes "<<curr.size()<<" with_loops "<<looped<<" simple "<<simple<<" seconds "<<sec()<<endl;
        if(n<12)curr.swap(next);
    }
    assert(curr.size()==365);
    vector<string> parents(curr.begin(),curr.end());sort(parents.begin(),parents.end());
    // Increasing simplified size puts the most expensive parents last.
    stable_sort(parents.begin(),parents.end(),[](auto& a,auto& b){
        return columns(unpack(12,a)).size()<columns(unpack(12,b)).size();});
    int ct=0;
    for(auto& p:parents){
        screen(unpack(12,p));ct++;
        if(ct%25==0||ct==365){
            cout<<"parents "<<ct<<" rank7 restrictions "<<tested<<" distinct Gamma "<<pol.size()
                <<" separator exceptions "<<badsep<<" minima";
            for(ll x:minima)cout<<" "<<x;cout<<" seconds "<<sec()<<endl;
        }
        if(sec()>275&&ct<365){cout<<"partial only"<<endl;break;}
    }
    cout<<"parents by simplified size";for(auto [m,k]:widths)cout<<" "<<m<<":"<<k;cout<<endl;
    if(pol.size()){
        cout<<"lex endpoints";for(V g:{*pol.begin(),*pol.rbegin()}){cout<<" [";for(ll x:g)cout<<" "<<x;cout<<"]";}cout<<endl;
    }
}
'''
with tempfile.TemporaryDirectory(prefix="cographic7-") as tmp:
    w=Path(tmp)
    (w/"main.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-march=native","main.cpp","-o","main"],cwd=w,check=True)
    subprocess.run([str(w/"main")],cwd=w,check=True)
```
